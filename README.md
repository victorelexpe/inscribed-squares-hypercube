# Inscribed squares in Hamiltonian cycles of the hypercube

Sagols and Morales-Luna ([arXiv:1009.3304](https://arxiv.org/abs/1009.3304)) conjectured that *every Hamiltonian cycle of the hypercube \(Q_n\) contains the two opposite edges of some 4-cycle* (an inscribed square). This repository shows that the conjecture holds exactly for \(n \le 7\): certificates for \(n \le 7\), and a construction with proof for every \(n \ge 8\).

## Result

**Theorem.** For \(n \ge 2\), \(Q_n\) has a square-free Hamiltonian cycle **if and only if \(n \ge 8\)**. So the conjecture holds exactly for \(2 \le n \le 7\).

| n | Conjecture | Evidence |
|---|---|---|
| 2–7 | **true** | Even stronger: no 2-factor of \(Q_n\) is square-free. DRAT proofs verified by `drat-trim` for n = 3–7, with no symmetry-breaking assumption ([certificates](docs/CERTIFICATES.md)) |
| **≥ 8** | **false** | Theorem S lifts a *base pair* from \(Q_n\) to \(Q_{n+3}\) (proof in [the note](paper/note.pdf) and [CONSTRUCTION.md](docs/CONSTRUCTION.md)); base pairs for n = 8, 9, 10 in [`data/`](data). Explicit cycles for n = 8, 9, 10 in [`counterexamples/`](counterexamples); the construction is computer-checked for every n ≤ 20 |

Also: \(Q_8\) **decomposes into 4 edge-disjoint square-free Hamiltonian cycles** ([`data/decomposition_Q8.json`](data/decomposition_Q8.json)).

Note: [`paper/note.pdf`](paper/note.pdf). All numbers: [`docs/RESULTS.md`](docs/RESULTS.md).

## Verify the counterexamples

No dependencies, standard library only:

```bash
python counterexamples/independent_check.py counterexamples/*.json
python counterexamples/independent_check.py data/square_free_2factor_*.json   # square-free 2-factors
python counterexamples/check_base_pair.py data/base_pair_Q*.json             # base pairs for Theorem S
python counterexamples/check_decomposition.py data/decomposition_Q8.json     # square-free decomposition of Q_8
python construct.py data/base_pair_Q8.json --up-to 20                        # lift and re-verify
```

It checks that each cycle is Hamiltonian, then checks every 2-face of the cube, and every pair of cycle edges against the literal definition.

## Reproduce

```bash
pip install -r requirements.txt
python -m pytest -q

python cnf_search.py --n 8                            # finds a square-free Hamiltonian cycle (~1 min on a laptop; n = 9, 10: ~2–3 min)
python cnf_search.py --n 7 --certify --no-symmetry    # DRAT certificate for n = 7 (needs kissat, drat-trim)
python sat_search.py --n 7 --depth 10 --shard 0/1     # independent CP-SAT check of n = 7
```

## Contents

| Path | Contents |
|---|---|
| `verifier.py` | Exact checker for Hamiltonian cycles and inscribed squares |
| `cnf_search.py` | SAT search with lazy connectivity cuts, cube-and-conquer, DRAT certificates |
| `sat_search.py` | CP-SAT search: existence, minimum number of squares, cube-and-conquer |
| `symmetric_search.py` | Search for square-free cycles invariant under a chosen automorphism |
| `decompose.py` | Square-free Hamiltonian decompositions (n even) |
| `pair_search.py`, `construct.py` | Base pairs and construction S (from n to n + 3), towards every n ≥ 8 |
| `counterexamples/` | The Q_8, Q_9 and Q_10 cycles and the standalone verifier |
| `data/` | Square-free 2-factors of Q_8, Q_9, Q_10; half-turn symmetric square-free cycles of Q_8, Q_9 |
| `paper/` | Note (LaTeX + PDF) |
| `tests/` | pytest suite |
| `docs/` | [Results](docs/RESULTS.md) · [Reviewer's guide](docs/REVIEW.md) · [Certificates](docs/CERTIFICATES.md) · [Towards every n ≥ 8](docs/CONSTRUCTION.md) · [Methods](docs/METHODS.md) · [Literature](docs/LITERATURE.md) · [Roadmap](docs/ROADMAP.md) |

The exploratory work (heuristic search, LLM agents for lemmas) lives in [hypercube-inscribed-squares](https://github.com/victorelexpe/hypercube-inscribed-squares).
