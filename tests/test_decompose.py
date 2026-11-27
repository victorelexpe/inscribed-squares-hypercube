import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
pytest.importorskip("pysat")

from hypercube_squares import decompose  # noqa: E402


@pytest.mark.parametrize("n", [4, 6])
def test_decomposition_machinery(n):
    out = decompose.search(n, 60, squares=False)
    assert out["status"] == "SAT"
    decompose.check_decomposition(n, out["cycles"])


@pytest.mark.parametrize("n", [4, 6])
def test_no_square_free_decomposition_below_8(n):
    assert decompose.search(n, 60)["status"] == "UNSAT"
