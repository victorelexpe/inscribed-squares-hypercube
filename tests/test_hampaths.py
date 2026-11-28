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
