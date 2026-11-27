import itertools
import json
import os
import random
import sys
from functools import lru_cache

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from hypercube_squares.verifier import (  # noqa: E402
    binary_reflected_gray_code,
    count_inscribed_squares,
    find_inscribed_square,
    is_hamiltonian_cycle,
    square_to_vertices,
)

ortools = pytest.importorskip("ortools")
from hypercube_squares import cpsat as sat_search  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


@lru_cache(maxsize=None)
def random_cycles(n: int, k: int = 6) -> tuple:
    """Diverse Hamiltonian cycles: CP-SAT with random edge weights (no square constraint)."""
    out = []
    for seed in range(k):
        m, arc = sat_search.build_model(n, squares=None, symmetry=False)
        rng = random.Random(seed)
        m.Maximize(sum(rng.randrange(100) * lit for lit in arc.values()))
        s = cp_model.CpSolver()
        s.parameters.max_time_in_seconds = 3
        s.parameters.num_workers = 2
        s.Solve(m)
        out.append(tuple(sat_search.extract_cycle(s, arc, 1 << n)))
    return tuple(out)


def brute_force_count(cycle, n):
    """Reference O(N^2) count straight from the definition."""
    N = len(cycle)
    edges = [(cycle[i], cycle[(i + 1) % N]) for i in range(N)]
    cnt = 0
    for (a, b), (c, d) in itertools.combinations(edges, 2):
        if {a, b} & {c, d}:
            continue
        if ((a ^ c).bit_count() == 1 and (b ^ d).bit_count() == 1) or \
           ((a ^ d).bit_count() == 1 and (b ^ c).bit_count() == 1):
            cnt += 1
    return cnt


@pytest.mark.parametrize("n", range(2, 8))
def test_gray_code_is_hamiltonian(n):
    assert is_hamiltonian_cycle(binary_reflected_gray_code(n), n)


def test_rejects_invalid_cycles():
    g = binary_reflected_gray_code(4)
    assert not is_hamiltonian_cycle(g[:-1], 4)
    bad = g[:]
    bad[3], bad[7] = bad[7], bad[3]
    assert not is_hamiltonian_cycle(bad, 4)


@pytest.mark.parametrize("n", [3, 4, 5, 6])
def test_fast_count_matches_definition(n):
    for cyc in random_cycles(n) + (tuple(binary_reflected_gray_code(n)),):
        assert count_inscribed_squares(list(cyc), n) == brute_force_count(cyc, n)


def test_witness_is_a_real_square():
    for cyc in random_cycles(5):
        a, b, c, d = square_to_vertices(find_inscribed_square(list(cyc), 5))
        for u, v in [(a, b), (b, c), (c, d), (d, a)]:
            assert (u ^ v).bit_count() == 1


@pytest.mark.parametrize("n", [8, 9, 10])
def test_counterexamples(n):
    data = json.load(open(os.path.join(ROOT, "data", "counterexamples", f"Q{n}.json")))
    cyc = data["cycle"]
    assert data["n"] == n and is_hamiltonian_cycle(cyc, n)
    assert count_inscribed_squares(cyc, n) == 0
    assert brute_force_count(cyc, n) == 0


@pytest.mark.parametrize("n", range(2, 8))
def test_sat_model_finds_hamiltonian_cycles_without_square_constraint(n):
    """Regression guard: the model must admit Hamiltonian cycles."""
    status, cycle, _, _ = sat_search.solve(n, 30, 2, squares=None)
    assert status in ("OPTIMAL", "FEASIBLE") and is_hamiltonian_cycle(cycle, n)


@pytest.mark.parametrize("n", [2, 3, 4, 5])
def test_sat_confirms_known_cases(n):
    assert sat_search.solve(n, 60, 2)[0] == "INFEASIBLE"


@pytest.mark.parametrize("n,optimum", [(3, 6), (4, 12)])
def test_sat_minimum_squares(n, optimum):
    status, cycle, _, (obj, _) = sat_search.solve(n, 60, 2, squares="soft")
    assert status == "OPTIMAL" and round(obj) == optimum == count_inscribed_squares(cycle, n)


def canonical_prefix(cycle, start, direction, depth):
    N = len(cycle)
    seq = [cycle[(start + direction * k) % N] for k in range(depth + 1)]
    relabel, out, cur = {}, [0], 0
    for a, b in zip(seq, seq[1:]):
        d = (a ^ b).bit_length() - 1
        relabel.setdefault(d, len(relabel))
        cur ^= 1 << relabel[d]
        out.append(cur)
    return out


@pytest.mark.parametrize("n,depth", [(4, 6), (5, 7), (6, 8)])
def test_prefix_split_covers_every_cycle(n, depth):
    """Symmetry reduction of the cube-and-conquer split is complete."""
    allowed = {tuple(p) for p in sat_search.enumerate_prefixes(n, depth, prune_squares=False)}
    for cyc in random_cycles(n):
        for start in range(0, len(cyc), 3):
            for direction in (1, -1):
                assert tuple(canonical_prefix(cyc, start, direction, depth)) in allowed


@pytest.mark.parametrize("n,depth", [(5, 6), (6, 8)])
def test_split_solves_known_cases(n, depth):
    for p in sat_search.enumerate_prefixes(n, depth):
        assert sat_search.solve(n, 30, 2, "hard", False, prefix=p)[0] == "INFEASIBLE"


def test_symmetric_search_respects_the_automorphism():
    """Without square clauses, a complement-invariant Hamiltonian cycle of Q_4 is found and is invariant."""
    pytest.importorskip("pysat")
    from hypercube_squares import symmetric as ss

    perm, mask = ss.parse_automorphism("complement", 4)
    out = ss.search(4, perm, mask, time_limit=60, squares=False)
    assert out["status"] == "SAT"
    cyc = out["cycle"]
    assert is_hamiltonian_cycle(cyc, 4)
    edges = {frozenset((cyc[i], cyc[(i + 1) % 16])) for i in range(16)}
    assert {frozenset(ss.apply(perm, mask, v) for v in e) for e in edges} == edges


def test_antipodal_q8_cycle():
    data = json.load(open(os.path.join(ROOT, "data", "symmetric", "Q8_antipodal.json")))
    cyc = data["cycle"]
    assert is_hamiltonian_cycle(cyc, 8) and count_inscribed_squares(cyc, 8) == 0
    N = len(cyc)
    assert all(cyc[(i + N // 2) % N] == cyc[i] ^ 0xFF for i in range(N))  # complement = rotation by half


@pytest.mark.parametrize("n", [5, 6, 7, 8])
def test_no_invariance_under_small_translations(n):
    """Lemma 2: no square-free Hamiltonian cycle is invariant under XOR with a vector of weight 1 or 2."""
    pytest.importorskip("pysat")
    from hypercube_squares import symmetric as ss

    for mask in (0b1, 0b11):
        out = ss.search(n, list(range(n)), mask, time_limit=60)
        assert out["status"] == "UNSAT"


def test_halfturn_q9_cycle():
    data = json.load(open(os.path.join(ROOT, "data", "symmetric", "Q9_halfturn.json")))
    cyc = data["cycle"]
    assert is_hamiltonian_cycle(cyc, 9) and count_inscribed_squares(cyc, 9) == 0
    N = len(cyc)
    assert all(cyc[(i + N // 2) % N] == cyc[i] ^ 0b011111111 for i in range(N))
