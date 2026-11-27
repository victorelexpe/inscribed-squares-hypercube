import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
pytest.importorskip("pysat")

from pysat.solvers import Solver  # noqa: E402

from hypercube_squares import construction as construct  # noqa: E402
from hypercube_squares.cnf import HypercubeCNF  # noqa: E402
from hypercube_squares.pairs import alternating_8cycles, cycle_edges, three_disjoint  # noqa: E402
from hypercube_squares.verifier import is_hamiltonian_cycle, iter_inscribed_squares  # noqa: E402


def toy_base_pair(n=6):
    """Two edge-disjoint Hamiltonian cycles of Q_n (squares allowed) with 3 disjoint alternating 8-cycles."""
    import random

    from hypercube_squares import cpsat as sat_search
    from ortools.sat.python import cp_model

    m, arc = sat_search.build_model(n, squares=None, symmetry=False)
    rng = random.Random(0)
    m.Maximize(sum(rng.randrange(100) * lit for lit in arc.values()))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 5
    solver.Solve(m)
    C = sat_search.extract_cycle(solver, arc, 1 << n)
    D = HypercubeCNF(n, symmetry=False, squares=False)
    with Solver(name="cadical195", bootstrap_with=D.clauses + [[-D.edge(u, v)] for u, v in cycle_edges(C)]) as s:
        for _ in range(5000):
            assert s.solve()
            comps = D.components(s.get_model())
            if len(comps) > 1:
                for S in comps:
                    s.add_clause(D.cut_clause(S))
                continue
            walks = three_disjoint(alternating_8cycles(C, comps[0]))
            if walks:
                return C, comps[0], walks
            s.add_clause([-D.edge(u, v) for u, v in cycle_edges(comps[0])])
    pytest.skip("no toy base pair found")


def test_lift_structure_and_that_squares_never_cross_copies():
    n = 6
    C, D, walks = toy_base_pair(n)
    m, C2, D2, W2 = construct.lift(n, C, D, walks)
    assert m == n + 3
    for cyc in (C2, D2):
        assert is_hamiltonian_cycle(cyc, m)
    assert not cycle_edges(C2) & cycle_edges(D2)
    EC2, ED2 = cycle_edges(C2), cycle_edges(D2)
    for w in W2:  # new walks alternate C', D'
        for k in range(8):
            assert construct.ek(w[k], w[(k + 1) % 8]) in (EC2 if k % 2 == 0 else ED2)
    # Lifting theorem, cases (b) and (c): every inscribed square of C' or D' lies inside one copy
    # and uses only directions < n (the base cycles here are not square-free, so squares exist).
    mask = (1 << n) - 1
    for cyc in (C2, D2):
        squares = list(iter_inscribed_squares(cyc, m))
        assert squares, "toy example should have squares inside copies"
        for (low1, d1), (low2, d2) in squares:
            assert d1 < n and d2 < n
            assert low1 >> n == low2 >> n  # same copy


@pytest.mark.parametrize("n", [8, 9, 10])
def test_base_pairs_lift(n):
    import json

    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    d = json.load(open(os.path.join(root, "data", "base_pairs", f"Q{n}.json")))
    construct.check_base_pair(d["n"], d["C"], d["D"], d["walks"])
    m, C2, D2, W2 = construct.lift(d["n"], d["C"], d["D"], d["walks"])
    construct.check_base_pair(m, C2, D2, W2)  # square-free, edge-disjoint, walks alternate
