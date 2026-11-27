"""
Exact CP-SAT search for a Hamiltonian cycle of Q_n with NO inscribed square.

  FEASIBLE   -> a counterexample to the conjecture (re-verified independently
                and saved to results/).
  INFEASIBLE -> CP-SAT reports that none exists for this n.

Model
-----
* One Boolean per *directed* arc u->v; ``AddCircuit`` forces a single
  Hamiltonian circuit. An undirected edge is used iff x[u,v] + x[v,u] = 1.
  (The previous version reused one literal for both directions, which makes
  the circuit constraint infeasible for every n >= 2 — even with no square
  constraints — so its "PROVEN" messages were meaningless.)
* For every 2-face, at most one of each pair of opposite edges is used.
* Symmetry breaking (sound because square-freeness is invariant under the
  automorphisms of Q_n): translate so a given vertex is 0, permute coordinates
  so its two cycle neighbours are 1 and 2, and orient the cycle 0 -> 1.
* Always-valid cut: each dimension is crossed an even number (>= 2) of times.
* ``--paper-cuts`` adds results proved by Sagols & Morales-Luna (2010):
  parity balance of i-th dimension edges, and "a cycle with more than
  2^(n-2) edges in one dimension has an inscribed square". These prune a lot
  but make an INFEASIBLE answer depend on those theorems too.

Cube-and-conquer (``--depth``): the search is split into independent
subproblems by fixing the first edges of the cycle (canonical up to symmetry).
Results go to a JSONL file, so runs can be resumed and sharded across machines.

Usage:
    python -m hypercube_squares.cpsat --n 5 --time_limit 60
    python -m hypercube_squares.cpsat --n 7 --time_limit 3600 --workers 16 --paper-cuts
    python -m hypercube_squares.cpsat --n 7 --depth 12 --count
    python -m hypercube_squares.cpsat --n 7 --depth 12 --shard 0/8 --time_limit 600
"""

from __future__ import annotations

import argparse
import time

from ortools.sat.python import cp_model

from .verifier import count_inscribed_squares, is_hamiltonian_cycle


def enumerate_prefixes(n: int, depth: int, prune_squares: bool = True) -> list[list[int]]:
    """All canonical square-free paths 0 -> 1 -> ... with ``depth`` edges.

    Symmetry reduction (sound for square-free Hamiltonian cycles): translate a
    chosen cycle vertex to 0 and permute coordinates so that dimensions appear
    in the order 0, 1, 2, ... along the cycle (first-appearance order). Every
    square-free Hamiltonian cycle has such an image, so the subproblems below
    cover the whole search space. Paths that already contain an inscribed
    square are pruned.
    """
    out: list[list[int]] = []
    path = [0, 1]
    seen = {0, 1}
    mark = bytearray((1 << n) * n)
    mark[0 * n + 0] = 1  # edge {0,1}

    def creates_square(low: int, d: int) -> bool:
        for e in range(n):
            if e != d and mark[(low ^ (1 << e)) * n + d]:
                return True
        return False

    def dfs(max_dim: int):
        if len(path) - 1 == depth:
            out.append(path[:])
            return
        cur = path[-1]
        for d in range(min(max_dim + 1, n - 1) + 1):
            v = cur ^ (1 << d)
            if v in seen:
                continue
            low = cur & ~(1 << d)
            if prune_squares and creates_square(low, d):
                continue
            mark[low * n + d] = 1
            path.append(v)
            seen.add(v)
            dfs(max(max_dim, d))
            seen.discard(v)
            path.pop()
            mark[low * n + d] = 0

    dfs(0)
    return out


def build_model(n: int, squares="hard", symmetry: bool = True, paper_cuts: bool = False,
                prefix: list[int] | None = None):
    """squares: "hard" (forbid), "soft" (minimise their number) or None/False (ignore)."""
    N = 1 << n
    m = cp_model.CpModel()
    arc = {}
    for u in range(N):
        for d in range(n):
            v = u ^ (1 << d)
            arc[u, v] = m.NewBoolVar(f"x_{u}_{v}")
    m.AddCircuit([(u, v, lit) for (u, v), lit in arc.items()])

    def used(u: int, v: int):
        return arc[u, v] + arc[v, u]

    # edge (low, d) -> linear expression
    edge = {}
    for low in range(N):
        for d in range(n):
            if not low >> d & 1:
                edge[low, d] = used(low, low | (1 << d))

    penalties = []
    if squares:
        def opposite(e1, e2):
            if squares == "soft":
                b = m.NewBoolVar("")
                m.Add(e1 + e2 <= 1 + b)
                penalties.append(b)
            else:
                m.Add(e1 + e2 <= 1)

        for low in range(N):
            for d in range(n):
                if low >> d & 1:
                    continue
                for e in range(d + 1, n):
                    if low >> e & 1:
                        continue
                    # face {low, low^d, low^e, low^d^e}
                    opposite(edge[low, d], edge[low | (1 << e), d])
                    opposite(edge[low, e], edge[low | (1 << d), e])
        if squares == "soft":
            m.Minimize(sum(penalties))

    for d in range(n):
        dim = [edge[low, d] for low in range(N) if not low >> d & 1]
        k = m.NewIntVar(1, N // 4, f"half_dim_{d}")
        m.Add(sum(dim) == 2 * k)
        if paper_cuts:
            even = [edge[low, d] for low in range(N) if not low >> d & 1 and low.bit_count() % 2 == 0]
            odd = [edge[low, d] for low in range(N) if not low >> d & 1 and low.bit_count() % 2 == 1]
            m.Add(sum(even) == sum(odd))
            if squares == "hard" and n >= 3:
                m.Add(sum(dim) <= 1 << (n - 2))

    if prefix:
        # the cycle starts with this path (replaces the default symmetry breaking)
        for u, v in zip(prefix, prefix[1:]):
            m.Add(arc[u, v] == 1)
    elif symmetry and n >= 2:
        m.Add(arc[0, 1] == 1)
        m.Add(arc[2, 0] == 1)

    return m, arc


def extract_cycle(solver: cp_model.CpSolver, arc: dict, N: int) -> list[int]:
    succ = {u: v for (u, v), lit in arc.items() if solver.BooleanValue(lit)}
    cycle, v = [0], succ[0]
    while v != 0:
        cycle.append(v)
        v = succ[v]
    assert len(cycle) == N
    return cycle


def solve(n: int, time_limit: float = 60.0, workers: int = 8, squares="hard",
          symmetry: bool = True, paper_cuts: bool = False, log: bool = False,
          prefix: list[int] | None = None):
    """Return (status_name, cycle_or_None, seconds, (objective, bound) | None)."""
    model, arc = build_model(n, squares, symmetry, paper_cuts, prefix)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_workers = workers
    solver.parameters.log_search_progress = log
    t = time.time()
    status = solver.Solve(model)
    dt = time.time() - t
    name = solver.StatusName(status)
    cycle = None
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        cycle = extract_cycle(solver, arc, 1 << n)
    return name, cycle, dt, (solver.ObjectiveValue(), solver.BestObjectiveBound()) if squares == "soft" else None


def run_split(n: int, depth: int, shard: tuple[int, int], time_limit: float, workers: int,
              paper_cuts: bool) -> None:
    """Solve every prefix subproblem, appending results to a resumable JSONL file."""
    import json
    from pathlib import Path

    prefixes = enumerate_prefixes(n, depth)
    i, k = shard
    mine = [p for idx, p in enumerate(prefixes) if idx % k == i]
    out_dir = Path(__file__).resolve().parent.parent / "results"
    out_dir.mkdir(exist_ok=True)
    tag = "_cuts" if paper_cuts else ""
    path = out_dir / f"sat_split_Q{n}_d{depth}{tag}.jsonl"

    done = {}
    if path.exists():
        for line in path.read_text().splitlines():
            r = json.loads(line)
            if r["status"] in ("INFEASIBLE", "FEASIBLE", "OPTIMAL"):
                done[tuple(r["prefix"])] = r["status"]

    todo = [p for p in mine if tuple(p) not in done]
    print(f"Q_{n}: {len(prefixes)} subproblems at depth {depth}; shard {i}/{k} has {len(mine)}, "
          f"{len(mine) - len(todo)} already solved -> {len(todo)} to do. Results: {path}")
    t_all = time.time()
    for idx, p in enumerate(todo, 1):
        status, cycle, dt, _ = solve(n, time_limit, workers, "hard", False, paper_cuts, prefix=p)
        rec = {"prefix": p, "status": status, "seconds": round(dt, 2)}
        if cycle is not None:
            assert is_hamiltonian_cycle(cycle, n) and count_inscribed_squares(cycle, n) == 0
            rec["cycle"] = cycle
        with open(path, "a") as f:
            f.write(json.dumps(rec) + "\n")
        print(f"[{idx}/{len(todo)}] {status:10s} {dt:7.1f}s  prefix={p}")
        if cycle is not None:
            from .verifier import save_square_free
            print(f"*** COUNTEREXAMPLE FOUND — saved to {save_square_free(cycle, n, 'cp-sat-split')} ***")
            return

    # summary over the whole file (all shards that wrote to it)
    statuses = {}
    for line in path.read_text().splitlines():
        r = json.loads(line)
        statuses[tuple(r["prefix"])] = r["status"]
    solved = sum(1 for p in prefixes if statuses.get(tuple(p)) == "INFEASIBLE")
    open_ = [p for p in prefixes if statuses.get(tuple(p)) != "INFEASIBLE"]
    print(f"Done in {time.time() - t_all:.0f}s. INFEASIBLE: {solved}/{len(prefixes)}; open: {len(open_)}")
    if not open_:
        extra = " (relies on the --paper-cuts theorems)" if paper_cuts else ""
        print(f"All subproblems INFEASIBLE: every Hamiltonian cycle of Q_{n} has an inscribed square{extra}.")
    else:
        print("Re-run (optionally with a larger --time_limit or --depth) to retry the open ones.")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--n", type=int, default=5)
    p.add_argument("--time_limit", type=float, default=60.0)
    p.add_argument("--workers", type=int, default=8)
    p.add_argument("--paper-cuts", action="store_true", help="add theorems from arXiv:1009.3304 as constraints")
    p.add_argument("--no-symmetry", action="store_true")
    p.add_argument("--log", action="store_true", help="show CP-SAT search log")
    p.add_argument("--minimize", action="store_true",
                   help="instead of forbidding squares, find the minimum number of inscribed squares")
    p.add_argument("--depth", type=int, default=0,
                   help="split into subproblems by fixing the first DEPTH edges (cube-and-conquer)")
    p.add_argument("--shard", default="0/1", help="with --depth: run only shard i of k, e.g. 3/16")
    p.add_argument("--count", action="store_true", help="with --depth: just print the number of subproblems")
    a = p.parse_args()

    if a.depth:
        if a.count:
            print(len(enumerate_prefixes(a.n, a.depth)))
            return
        i, k = map(int, a.shard.split("/"))
        run_split(a.n, a.depth, (i, k), a.time_limit, a.workers, a.paper_cuts)
        return

    if a.minimize:
        status, cycle, dt, (obj, bound) = solve(a.n, a.time_limit, a.workers, "soft", not a.no_symmetry, False, a.log)
        print(f"Q_{a.n}: {status} in {dt:.1f}s — best cycle has {obj:.0f} squares, lower bound {bound:.0f}")
        if cycle:
            assert count_inscribed_squares(cycle, a.n) == round(obj)
            print(cycle)
        return

    print(f"Q_{a.n}: searching for a square-free Hamiltonian cycle "
          f"(limit {a.time_limit}s, {a.workers} workers, paper_cuts={a.paper_cuts})")
    status, cycle, dt, _ = solve(a.n, a.time_limit, a.workers, "hard", not a.no_symmetry, a.paper_cuts, a.log)
    print(f"Status: {status}  ({dt:.1f}s)")

    if cycle is not None:
        ok = is_hamiltonian_cycle(cycle, a.n) and count_inscribed_squares(cycle, a.n) == 0
        if not ok:
            raise SystemExit("BUG: solver returned a cycle that fails independent verification")
        from .verifier import save_square_free
        path = save_square_free(cycle, a.n, "cp-sat")
        print(f"*** COUNTEREXAMPLE FOUND and independently verified — saved to {path} ***")
        print(cycle)
    elif status == "INFEASIBLE":
        extra = " (relies on the --paper-cuts theorems)" if a.paper_cuts else ""
        print(f"CP-SAT: every Hamiltonian cycle of Q_{a.n} has an inscribed square{extra}.")
        print("Note: this is a solver result, not a checked certificate.")
    else:
        print("No answer within the time limit.")


if __name__ == "__main__":
    main()
