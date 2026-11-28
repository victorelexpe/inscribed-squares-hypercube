import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
pytest.importorskip("pysat")

from pysat.solvers import Solver  # noqa: E402

from hypercube_squares import hampaths  # noqa: E402


class NoSquares(hampaths.PathCNF):
    def _squares(self):  # drop the square clauses: plain Hamiltonian paths
        pass


@pytest.mark.parametrize("n", [3, 4, 5])
def test_encoding_finds_plain_hamiltonian_paths(n):
    F = NoSquares(n)
    with Solver(name="cadical195", bootstrap_with=F.clauses) as s:
        while True:
            assert s.solve()
            adj = F.graph(s.get_model())
            comps = F.components(adj)
            if len(comps) == 1:
                break
            for S in comps:
                s.add_clause(F.cut_clause(S))
    ends = adj[F.N]
    assert len(ends) == 2
    degs = sorted(len([w for w in adj[v] if w != F.N]) for v in range(F.N))
    assert degs.count(1) == 2 and degs.count(2) == F.N - 2


@pytest.mark.parametrize("n", [3, 4, 5, 6])
def test_no_square_free_hamiltonian_path_for_small_n(n):
    assert hampaths.solve(n, fix_start=False)["status"] == "UNSAT"


def _run_checker(tmp_path, n, clauses, nvars):
    import subprocess
    f = tmp_path / "f.cnf"
    f.write_text(f"p cnf {nvars} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
    checker = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "verify", "check_path_formula.py")
    return subprocess.run([sys.executable, "-I", checker, str(n), str(f)], capture_output=True, text=True)


@pytest.mark.parametrize("n", [3, 4])
def test_path_formula_checker_accepts_generated_formula(tmp_path, n):
    F = hampaths.PathCNF(n)
    r = _run_checker(tmp_path, n, F.clauses, F.top)
    assert r.returncode == 0 and r.stdout.startswith("OK"), r.stdout


def test_path_formula_checker_rejects_overconstrained_formulas(tmp_path):
    F = hampaths.PathCNF(4)
    forbid_end = F.clauses + [[-F.apex[5]]]                  # vertex 5 may not be an end
    adjacent = F.clauses + [[-F.edge(0, 1), -F.edge(0, 2)]]  # two adjacent edges, not opposite
    for bad in (forbid_end, adjacent):
        r = _run_checker(tmp_path, 4, bad, F.top)
        assert r.returncode == 1 and r.stdout.startswith("FAIL"), r.stdout
