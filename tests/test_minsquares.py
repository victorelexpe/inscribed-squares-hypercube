import json
import os
import subprocess
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
pytest.importorskip("pysat")

from hypercube_squares import minsquares  # noqa: E402

CHECKER = os.path.join(ROOT, "verify", "check_minsq_formula.py")


@pytest.mark.parametrize("n,minimum", [(3, 6), (4, 12)])
def test_minimum_matches_brute_force_values(n, minimum):
    _, low, _ = minsquares.minimize(n, start=minimum + 3, log=lambda *_: None)
    assert low == minimum


def _write(tmp_path, F, clauses, cut_sets):
    cnf, cuts = tmp_path / "f.cnf", tmp_path / "cuts.json"
    cnf.write_text(f"p cnf {F.top} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
    cuts.write_text(json.dumps({"n": F.n, "K": F.K, "cut_sets": cut_sets}))
    return subprocess.run([sys.executable, "-I", CHECKER, str(cnf), str(cuts)], capture_output=True, text=True)


def test_checker_accepts_formula_with_cuts(tmp_path):
    status, _, F = minsquares.solve(4, 11, log=lambda *_: None)
    assert status == "UNSAT" and F.cut_sets
    r = _write(tmp_path, F, F.clauses, F.cut_sets)
    assert r.returncode == 0 and r.stdout.startswith("OK"), r.stdout


def test_checker_rejects_mutations(tmp_path):
    status, _, F = minsquares.solve(4, 11, log=lambda *_: None)
    S = F.cut_sets[0]
    mutations = [
        (F.clauses[:-1], F.cut_sets),                                 # a cut without its set
        (F.clauses + [[F.edge(0, 1)]], F.cut_sets),                   # an extra constraint
        ([c for c in F.clauses if c != [-F.pairs[0][0], -F.pairs[0][1], F.E + 1]], F.cut_sets),  # pair clause dropped
        (F.clauses[:-1] + [F.clauses[-1][:-1]], F.cut_sets),          # a cut missing one edge
        (F.clauses, F.cut_sets[:-1] + [S + [x for x in range(16) if x not in S][:1]]),  # wrong set
    ]
    for clauses, cuts in mutations:
        r = _write(tmp_path, F, clauses, cuts)
        assert r.returncode == 1 and r.stdout.startswith("FAIL"), r.stdout


def test_equi_independent_checker():
    import json, subprocess, sys, tempfile
    from pathlib import Path
    root = Path(__file__).resolve().parent.parent
    script = root / "verify/check_equi_independent.py"
    ok = subprocess.run([sys.executable, str(script), str(root / "data/equi_independent/Q6.json")],
                        capture_output=True, text=True)
    assert ok.returncode == 0 and "alpha_=(Q_6) >= 20" in ok.stdout
    S = json.loads((root / "data/equi_independent/Q6.json").read_text())["set"]
    for bad in ([1] + S[1:], S[:-1]):
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
            json.dump({"n": 6, "set": bad}, f)
        r = subprocess.run([sys.executable, str(script), f.name], capture_output=True, text=True)
        assert r.returncode == 1
