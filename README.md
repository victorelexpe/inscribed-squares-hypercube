# Square-free Hamiltonian cycles of the hypercube exist if and only if n ≥ 8

Sagols and Morales-Luna ([arXiv:1009.3304](https://arxiv.org/abs/1009.3304)) conjectured that *every Hamiltonian cycle of the hypercube \(Q_n\) contains the two opposite edges of some 4-cycle* (an **inscribed square**). This repository settles the conjecture.

## Result

**Theorem.** For \(n \ge 2\), \(Q_n\) has a square-free Hamiltonian cycle **if and only if \(n \ge 8\)**. So the conjecture holds exactly for \(2 \le n \le 7\).

| n | Conjecture | Evidence |
|---|---|---|
| 2–7 | **true** (for n = 7 the original proof has a gap, first pointed out in [Caleshu/math-conjectures](https://github.com/Caleshu/math-conjectures); our certificate settles it) | Even stronger: no 2-factor of \(Q_n\) is square-free. DRAT proofs verified by `drat-trim` for n = 3–7, with no symmetry-breaking assumption ([certificates](docs/CERTIFICATES.md)) |
| **≥ 8** | **false** | The lifting theorem (Theorem 2 of the note) lifts a *base pair* from \(Q_n\) to \(Q_{n+3}\) (proof in [the note](paper/note.pdf)); base pairs for n = 8, 9, 10 in [`data/base_pairs/`](data/base_pairs). **Formally verified in Lean 4 + Mathlib for every n ≥ 8** ([`lean/`](lean)) |

Also: \(Q_8\) **decomposes into 4 edge-disjoint square-free Hamiltonian cycles**.

The note is [`paper/note.pdf`](paper/note.pdf), archived on Zenodo: [doi:10.5281/zenodo.24637639](https://doi.org/10.5281/zenodo.24637639). To check the proof, start with the [reviewer's guide](docs/REVIEW.md).

## Verify

The scripts in `verify/` use only the Python standard library and import nothing from this repository:

```bash
python verify/check_cycle.py data/counterexamples/*.json        # square-free Hamiltonian cycles, n = 8, 9, 10
python verify/check_base_pair.py data/base_pairs/*.json         # base pairs for the lifting theorem
python verify/check_decomposition.py data/decompositions/Q8.json
python verify/check_cycle.py data/two_factors/*.json            # square-free 2-factors, n = 8, 9, 10
python verify/check_lifting.py data/base_pairs/Q8.json 20       # re-implements Theorem 2 from the note and lifts up to Q_20
python verify/check_formula.py 7 results/certificates/cnf_Q7_nosym.cnf   # the certified formula is exactly F_7
python verify/check_path_formula.py 7 results/paths_Q7.cnf          # every square-free Hamiltonian path satisfies the path formula
python verify/check_equi_independent.py data/equi_independent/Q6.json   # alpha_=(Q_6) >= 20: the gap in the original proof for n = 7
python verify/check_minsq_formula.py results/minsq_Q5_le15.cnf results/minsq_Q5_le15_cuts.json   # formula for 'at most 15 squares'
cd lean && lake exe cache get && lake build                       # Lean proof of the case n >= 8 (lifting theorem + base pairs)
```

## Reproduce

```bash
pip install -r requirements.txt
python -m pytest -q

python -m hypercube_squares.cnf --n 8                              # a square-free Hamiltonian cycle (~1 min)
python -m hypercube_squares.pairs data/counterexamples/Q8.json     # a base pair (~2 min)
python -m hypercube_squares.construction data/base_pairs/Q8.json --up-to 20
python -m hypercube_squares.cnf --n 7 --certify --no-symmetry      # DRAT certificate for n = 7 (needs kissat, drat-trim)
```

## Layout

```
hypercube_squares/   search, construction and checking code (python -m hypercube_squares.<module>)
  verifier.py        Hamiltonian cycles and inscribed squares
  cnf.py             SAT search with lazy connectivity cuts; DRAT certificates
  cpsat.py           CP-SAT search; minimum number of squares; cube-and-conquer
  pairs.py           base pairs for the lifting theorem
  construction.py    Lifting theorem: from Q_n to Q_(n+3)
  decompose.py       square-free Hamiltonian decompositions
  hampaths.py        square-free Hamiltonian paths (SAT; DRAT certificates)
  minsquares.py      minimum number of inscribed squares (SAT with lazy cuts; DRAT certificates)
  symmetric.py       square-free cycles with a prescribed symmetry
verify/              standalone checkers (standard library only)
data/
  counterexamples/   square-free Hamiltonian cycles of Q_8, Q_9, Q_10
  base_pairs/        base pairs for n = 8, 9, 10
  decompositions/    Q_8 split into 4 square-free Hamiltonian cycles
  two_factors/       square-free 2-factors of Q_8, Q_9, Q_10
  symmetric/         half-turn symmetric square-free cycles
  equi_independent/  an equi-independent set of Q_6 of size 20 (gap in the original proof for n = 7)
  min_squares/       a Hamiltonian cycle of Q_5 with the minimum number (16) of squares
lean/                Lean 4 + Mathlib proof that Q_n has a square-free Hamiltonian cycle for every n >= 8
paper/               the note (LaTeX + PDF)
docs/                results, certificates, construction, methods, literature, review guide, roadmap
tests/               pytest suite
```

Documentation: [Results](docs/RESULTS.md) · [Reviewer's guide](docs/REVIEW.md) · [Certificates](docs/CERTIFICATES.md) · [Construction](docs/CONSTRUCTION.md) · [Methods](docs/METHODS.md) · [Literature](docs/LITERATURE.md) · [Roadmap](docs/ROADMAP.md)

## License

Code (`hypercube_squares/`, `verify/`, `tests/`, `lean/`): [MIT](LICENSE). The note (`paper/`) and the data (`data/`): [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
