# Literature notes

Last checked: 2026-11-26 (web search).
**No later work on the conjecture was found.** A full pass over papers citing arXiv:1009.3304 (Google Scholar "cited by") is still pending.

## Source

F. Sagols, G. Morales-Luna, *Parity balance of the i-th dimension edges in Hamiltonian cycles of the hypercube*, arXiv:1009.3304.

- Conjecture 5.1: no Hamiltonian cycle of Q_n is square-free.
- A square counts whether the cycle traverses its two opposite edges in the same or opposite direction ("straight" and "twisted" squares). Our verifier counts both.
- Parity balance: in every Hamiltonian cycle, the i-edges of parity 0 and parity 1 are equally many.
- Proven for n ≤ 7 and for cycles with more than 2^(n-2) edges in one dimension. The bound is improved using the **equi-independence number** of Q_(n-1): the largest independent set with equally many vertices in each colour class.
- The authors contrast it with Erdős' conjecture on the maximum number of edges of a C4-free subgraph of Q_n. That conjecture bounds edges; this one asks for opposite edges of a 4-cycle inside any Hamiltonian cycle.

## Techniques from neighbouring problems

- **Fink's proof of Kreweras' conjecture** (every perfect matching of Q_n extends to a Hamiltonian cycle) works in K(Q_n) instead of Q_n. The stronger statement makes the induction hypothesis more flexible. Look for an analogous strengthening here.
- Ruskey–Savage conjecture (every matching extends): partial results by induction on the number of directions spanned, with computer-checked base cases (e.g. arXiv:2501.19029 verifies d ≤ 5 by computer). The same pattern (induction plus exhaustive small cases) may apply here.
