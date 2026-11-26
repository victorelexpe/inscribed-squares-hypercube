# Literature notes

Last checked: 2026-11-27. Nine web searches under different names for the problem: "inscribed square(s)", "opposite edges of a 4-cycle", "square-free Gray code / Hamiltonian cycle", the authors' names and "cited by", plus the arXiv record.

- arXiv:1009.3304 has a single version (v1, 2010-09-17), no journal reference and no comments.
- In Section 5 the authors state that computer experimentation suggests the conjecture holds for all n. They excluded n = 8 from their own computation because it grew too fast.
- **No later work resolving or disproving the conjecture was found**, and no paper citing it was found. This does not rule out unindexed work (theses, talks, non-English venues); contacting the authors is the remaining check.

## Source

F. Sagols, G. Morales-Luna, *Parity balance of the i-th dimension edges in Hamiltonian cycles of the hypercube*, arXiv:1009.3304.

- Conjecture 5.1: no Hamiltonian cycle of Q_n is square-free.
- A square counts whether the cycle traverses its two opposite edges in the same or opposite direction ("straight" and "twisted" squares). Our verifier counts both.
- Parity balance: in every Hamiltonian cycle, the i-edges of parity 0 and parity 1 are equally many.
- Proven for n ≤ 7 and for cycles with more than 2^(n-2) edges in one dimension. The bound is improved using the **equi-independence number** of Q_(n-1): the largest independent set with equally many vertices in each colour class.
- The authors contrast it with Erdős' conjecture on the maximum number of edges of a C4-free subgraph of Q_n. That conjecture bounds edges; this one asks for opposite edges of a 4-cycle inside any Hamiltonian cycle.

## Techniques from neighbouring problems

- Building Hamiltonian cycles of a product \(G \,\square\, C_4\) (or \(Q_n \times Q_2\)) by joining copies of edge-disjoint cycles of \(G\) is a standard tool, e.g. in decompositions of hypercubes into Hamiltonian cycles (P. Gregor, lecture notes on hypercubes). Construction S in [CONSTRUCTION.md](CONSTRUCTION.md) follows this pattern with \(Q_3\) and adds the square-freeness bookkeeping.

- **Fink's proof of Kreweras' conjecture** (every perfect matching of Q_n extends to a Hamiltonian cycle) works in K(Q_n) instead of Q_n. The stronger statement makes the induction hypothesis more flexible. Look for an analogous strengthening here.
- Ruskey–Savage conjecture (every matching extends): partial results by induction on the number of directions spanned, with computer-checked base cases (e.g. arXiv:2501.19029 verifies d ≤ 5 by computer). The same pattern (induction plus exhaustive small cases) may apply here.
