# Roadmap

## Done (2026-11-26)

- [x] **n ≤ 7 certified.** No 2-factor of \(Q_n\) is square-free; for n = 7, DRAT proof verified by drat-trim, with no symmetry breaking.
- [x] **Counterexamples for n = 8, 9, 10.** Square-free Hamiltonian cycles, independently verified.
- [x] Draft note in `paper/`.

## 1. Publish

- [ ] External check of the counterexample and of the definition used
- [ ] Contact the authors of arXiv:1009.3304
- [ ] Submit the note to arXiv (math.CO); attach the certificate files to a GitHub release

## 2. Every n ≥ 8 — ✅ done (pending review of Theorem S)

Is there a square-free Hamiltonian cycle of \(Q_n\) for every n ≥ 8?

- [x] n = 9 by `hypercube_squares/cnf.py` (113 s)
- [x] n = 10 by `hypercube_squares/cnf.py` (148 s)
- [ ] n = 11, 12 by `hypercube_squares/cnf.py`
- [x] Splitting lemma, no-naive-doubling corollary, small-translation and antipodal lemmas (proved, [CONSTRUCTION.md](CONSTRUCTION.md))
- [x] Antipodal square-free cycle of Q_8 (sequence S S)
- [ ] Antipodal / symmetric cycles for n = 9, 10, 11 (`hypercube_squares/symmetric.py`)
- [x] Construction S with proof: a base pair in Q_n gives one in Q_(n+3) ([CONSTRUCTION.md](CONSTRUCTION.md))
- [x] Base pair for n = 8 → every n ≡ 2 (mod 3), n ≥ 8
- [x] Base pairs for n = 9, 10 → **every n ≥ 8** (2026-11-27)
- [ ] Independent review of the proof of Theorem S

## 3. Data

- [x] Square-free Hamiltonian decomposition of Q_8 (4 cycles)
- [x] Minimum number of squares for n = 5: 16 (CP-SAT, uncertified)
- [ ] Square-free decompositions for every even n ≥ 8?

- [ ] Exact minimum number of inscribed squares for n = 5, 6, 7 (known: 6, 12 for n = 3, 4)
- [ ] Count square-free Hamiltonian cycles of \(Q_8\) up to symmetry
- [ ] Publish the sequences (OEIS)

## 4. Explain the threshold

- [ ] A human-readable proof that \(Q_n\) has no square-free 2-factor for n ≤ 7 (the SAT solver finds this quickly, which suggests a short local argument)
- [ ] AI-assisted search for lemmas and constructions (exploratory tools in [hypercube-inscribed-squares](https://github.com/victorelexpe/hypercube-inscribed-squares))
