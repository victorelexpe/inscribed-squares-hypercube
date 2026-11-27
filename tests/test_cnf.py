import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
pytest.importorskip("pysat")

from pysat.solvers import Solver  # noqa: E402

from hypercube_squares import cnf as c  # noqa: E402
from hypercube_squares.verifier import is_hamiltonian_cycle  # noqa: E402


def run(cnf):
    with Solver(name="cadical195", bootstrap_with=cnf.clauses) as s:
        return c.solve_lazy(cnf, s)


@pytest.mark.parametrize("n", [3, 4, 5, 6])
def test_no_square_free_cycle(n):
    cnf = c.HypercubeCNF(n)
    assert run(cnf)[0] == "UNSAT"


@pytest.mark.parametrize("n", [3, 4, 5, 6])
def test_encoding_finds_hamiltonian_cycles_without_square_clauses(n):
    """Regression guard: degree + lazy cuts must produce a real Hamiltonian cycle."""
    cnf = c.HypercubeCNF(n, squares=False)
    status, cyc = run(cnf)
    assert status == "SAT" and is_hamiltonian_cycle(cyc, n)


def test_cut_clause_is_boundary():
    cnf = c.HypercubeCNF(3, squares=False)
    S = [0, 1, 3, 2]  # the face x2 = 0
    cut = cnf.cut_clause(S)
    assert len(cut) == 4  # one dimension-2 edge per vertex of the face


def test_certificate_roundtrip(tmp_path):
    cnf = c.HypercubeCNF(4, squares=False)
    run(cnf)
    (tmp_path / "f.cnf").write_text(cnf.dimacs())
    (tmp_path / "cuts.json").write_text(__import__("json").dumps({"n": 4, "cut_sets": cnf.cut_sets}))
    # check_certificate rebuilds with squares=True, so compare a squares=True formula instead
    ref = c.HypercubeCNF(4)
    ref.cut_sets = cnf.cut_sets
    (tmp_path / "g.cnf").write_text(ref.dimacs())
    assert c.check_certificate(4, tmp_path / "g.cnf", tmp_path / "cuts.json")
    assert not c.check_certificate(4, tmp_path / "f.cnf", tmp_path / "cuts.json")
