"""Regenerate lean/Lifting/Data/Q{8,9,10}.lean from data/base_pairs/*.json.

Each sequence is stored as one natural number: entry t is bits t*n .. t*n+n-1.
pC, pD are the inverse tables (position of each vertex). Run from the repository root:
    python lean/gen_data.py && git diff --stat lean/Lifting/Data
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

for n in (8, 9, 10):
    d = json.loads((ROOT / f"data/base_pairs/Q{n}.json").read_text())
    enc = lambda seq: sum(v << (t * n) for t, v in enumerate(seq))  # noqa: E731

    def inv(seq):
        p = [0] * len(seq)
        for t, v in enumerate(seq):
            p[v] = t
        return p

    C, D = d["C"], d["D"]
    W1, W2 = d["walks"]
    (ROOT / f"lean/Lifting/Data/Q{n}.lean").write_text(f"""import Lifting.Sound

/-! Base pair of `Q_{n}` from `data/base_pairs/Q{n}.json`, encoded with `{n}`-bit fields. -/

namespace Hypercube.Data

def C{n} : ℕ := {enc(C)}
def pC{n} : ℕ := {enc(inv(C))}
def D{n} : ℕ := {enc(D)}
def pD{n} : ℕ := {enc(inv(D))}
def W1_{n} : ℕ := {enc(W1)}
def W2_{n} : ℕ := {enc(W2)}

theorem check{n} : Check.checkBasePair {n} C{n} pC{n} D{n} pD{n} W1_{n} W2_{n} = true := by
  decide +kernel

/-- The base pair of `Q_{n}`. -/
def basePair{n} : BasePair (Fin {n}) :=
  Check.basePairOfData {n} C{n} pC{n} D{n} pD{n} W1_{n} W2_{n} (by norm_num) check{n}

end Hypercube.Data
""")
