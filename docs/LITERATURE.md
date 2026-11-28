# Literature notes

Last checked: 2026-11-27. Nine web searches under different names for the problem: "inscribed square(s)", "opposite edges of a 4-cycle", "square-free Gray code / Hamiltonian cycle", the authors' names and "cited by", plus the arXiv record.

- arXiv:1009.3304 has a single version (v1, 2010-09-17), no journal reference and no comments.
- In Section 5 the authors state that computer experimentation suggests the conjecture holds for all n. They excluded n = 8 from their own computation because it grew too fast.
- **No later paper resolving or disproving the conjecture was found**, and no paper citing it was found. This does not rule out unindexed work (theses, talks, non-English venues); contacting the authors is the remaining check.

**Update 2026-11-28.** A public GitHub repository, [Caleshu/math-conjectures](https://github.com/Caleshu/math-conjectures) (folder `Conjectures/HypercubeSquares`), posted on 2026-11-26 at 05:45 UTC (GitHub push event; commit `c9ffa7a`) a square-free Hamiltonian cycle of Q_8 checked in Lean, and square-free cycles of Q_9 and Q_10 checked in Python. It was found independently of ours (a different cycle; our Q_8 cycle dates from 2026-11-26 19:20 UTC). That repository lists n = 7 as "claimed" (not checked with drat-trim) and leaves open whether square-free cycles exist for all n ≥ 8. It was also the first to point out the gap in the original proof for n = 7 described below (α₌(Q_6) = 20, proved there by hand, 2026-11-27), gives a hand proof for n ≤ 6, and has a DRUP certificate that Q_7 has no square-free 2-factor (with symmetry breaking, checked only by its own RUP checker; posted 2026-11-27 01:32 UTC). Our drat-trim-verified certificate for n = 7 was committed on 2026-11-26 at 18:57 UTC. The note cites it. The platform Left to Solve (lefttosolve.com, launched around 2026-11-26) lists open problems for AI agents; its site could not be read from here (TLS error), so we could not check whether this conjecture is listed there.

## Source

F. Sagols, G. Morales-Luna, *Parity balance of the i-th dimension edges in Hamiltonian cycles of the hypercube*, arXiv:1009.3304.

- Conjecture 5.1: no Hamiltonian cycle of Q_n is square-free.
- A square counts whether the cycle traverses its two opposite edges in the same or opposite direction ("straight" and "twisted" squares). Our verifier counts both.
- Parity balance: in every Hamiltonian cycle, the i-edges of parity 0 and parity 1 are equally many.
- Claimed for n ≤ 7 (Theorem 5.4) and proven for cycles with more than 2^(n-2) edges in one dimension. **The case n = 7 has a gap:** the proof needs 7·α₌(Q_6) < 128 and uses α₌(Q_6) = 16 (Table 1), but `data/equi_independent/Q6.json` is an equi-independent set of Q_6 of size 20 (`verify/check_equi_independent.py`; CP-SAT gives exactly 20), and 7·20 = 140. Their values 2, 4, 10 for n = 3, 4, 5 agree with ours, so the argument does cover n ≤ 6. Our DRAT certificate (no symmetry breaking, drat-trim and cake_lpr) settles n = 7; see also the repository above. The bound is improved using the **equi-independence number** of Q_(n-1): the largest independent set with equally many vertices in each colour class.
- The authors contrast it with Erdős' conjecture on the maximum number of edges of a C4-free subgraph of Q_n. That conjecture bounds edges; this one asks for opposite edges of a 4-cycle inside any Hamiltonian cycle.

## Techniques from neighbouring problems

- Building Hamiltonian cycles of a product \(G \,\square\, C_4\) (or \(Q_n \times Q_2\)) by joining copies of edge-disjoint cycles of \(G\) is a standard tool, e.g. in decompositions of hypercubes into Hamiltonian cycles (P. Gregor, lecture notes on hypercubes). Construction S in [CONSTRUCTION.md](CONSTRUCTION.md) follows this pattern with \(Q_3\) and adds the square-freeness bookkeeping.

- **Fink's proof of Kreweras' conjecture** (every perfect matching of Q_n extends to a Hamiltonian cycle) works in K(Q_n) instead of Q_n. The stronger statement makes the induction hypothesis more flexible. Look for an analogous strengthening here.
- Ruskey–Savage conjecture (every matching extends): partial results by induction on the number of directions spanned, with computer-checked base cases (e.g. arXiv:2501.19029 verifies d ≤ 5 by computer). The same pattern (induction plus exhaustive small cases) may apply here.
