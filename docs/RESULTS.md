# Results

**Main theorem:** \(Q_n\) has a square-free Hamiltonian cycle iff \(n \ge 8\) (for \(n \ge 2\)). For n ≥ 8 the proof is the lifting theorem (Theorem 2 of the note) in [CONSTRUCTION.md](CONSTRUCTION.md) plus the base pairs in `data/`; the sections below give the explicit examples and certificates.

All results from 2026-11-26, computed on a MacBook Pro (M1 Pro); see [CERTIFICATES.md](CERTIFICATES.md) for versions and file hashes.

## Definitions

A 2-face of \(Q_n\) is a 4-cycle \(v,\ v\oplus 2^i,\ v\oplus 2^i\oplus 2^j,\ v\oplus 2^j\). Its edges form two pairs of opposite edges. A subgraph has an **inscribed square** if it contains both edges of one opposite pair. Whether the cycle traverses them in the same or opposite direction does not matter (the paper's "straight" and "twisted" squares).

## n = 8: counterexample

A square-free Hamiltonian cycle of \(Q_8\), starting at vertex 0, given by its dimension sequence (the k-th vertex is the previous one with bit \(t_k\) flipped):

```
0237214012705143503423047046042542372302712072162712652160167031
0365367267051462042652452732742753423470476216205645620513512612
0534152357213215612302640347507512514653657124150460415314713716
0165472502634234752701241574621620365367167031631731061041651461
```

- **Found by** `hypercube_squares/cnf.py --n 8` (CaDiCaL via PySAT): 56 connectivity cuts, 54 s.
- **Edges per dimension:** 30, 38, 40, 28, 30, 30, 32, 28. All are below the paper's bound \(2^{n-2} = 64\), and every dimension satisfies the parity-balance theorem.
- **Verified** by `verify/check_cycle.py`, which uses only the Python standard library. It checks all 1792 faces of \(Q_8\), and all 32 640 pairs of cycle edges against the literal definition.

## n = 9: counterexample

A square-free Hamiltonian cycle of \(Q_9\), starting at vertex 0:

```
0531726541248605602847634138736205218723068405436723423165714718
0720357305816572153156230481267362163863580521821701861832837435
0684185624106456238632736027381357358753183061462843645135123067
8576836170145027135638204362472645682041047048041756752152463568
0576170314874837647237427461701648201581734035235435182785437407
4874520634734561372540685623865807437453826487481476286542143764
0134734625705763853245125402784538620674367125613520610735738426
4870182184584685345103560865862104107347581035681038605618014351
```

- **Found by** `hypercube_squares/cnf.py --n 9`: 39 connectivity cuts, 113 s.
- **Edges per dimension:** 48, 54, 50, 64, 62, 60, 62, 56, 56. Parity balance holds in every dimension.
- **Verified** by `verify/check_cycle.py`: all 4608 faces, all 130 816 pairs of cycle edges.

## n = 10: counterexample

A square-free Hamiltonian cycle of \(Q_{10}\) is in `data/counterexamples/Q10.json` (1024 vertices).

- **Found by** `hypercube_squares/cnf.py --n 10`: 50 connectivity cuts, 148 s.
- **Edges per dimension:** 98, 98, 96, 104, 100, 104, 104, 100, 106, 114. Parity balance holds in every dimension.
- **Verified** by `verify/check_cycle.py`: all 11 520 faces, all 523 776 pairs of cycle edges.

## n ≤ 7: the conjecture holds, for a stronger reason

A **2-factor** is a set of disjoint cycles covering all vertices (every vertex has degree 2). For \(2 \le n \le 7\), **no 2-factor of \(Q_n\) is square-free**, so connectivity of the cycle is not even needed.

| n | Evidence |
|---|---|
| 2 | The only 2-factor of \(Q_2\) is \(Q_2\) itself, which is a 2-face |
| 3–7 | kissat DRAT proofs **verified by drat-trim**, with no symmetry breaking (n = 7: 95 s, 356 MB). Cross-checked with CP-SAT without symmetry breaking. Hashes and environment: [CERTIFICATES.md](CERTIFICATES.md) |

For n = 7 this is the first complete proof: the argument of Sagols and Morales-Luna (Theorem 5.4) uses α₌(Q_6) = 16, but `data/equi_independent/Q6.json` gives an equi-independent set of size 20 (`verify/check_equi_independent.py`), and 7 · 20 ≥ 128, so their counting does not force a square. Their argument is valid for n ≤ 6.

An independent check with Hamiltonicity encoded directly (CP-SAT `AddCircuit`, cube-and-conquer at depth 10) also gives all 3059 subproblems of \(Q_7\) INFEASIBLE: 274 s of solver time, hardest subproblem 3.3 s.

## 2-factors for n ≥ 8

Square-free 2-factors **exist** for n = 8, 9 and 10, with 6, 4 and 7 cycles. Explicit examples are in [`data/`](../data); check them with `verify/check_cycle.py`. This explains why n = 8 is the threshold: from there on, square-freeness can only fail because of connectivity, and the counterexamples for n = 8, 9, 10 show that it does not.

## Square-free Hamiltonian decomposition of Q_8

\(Q_8\) is the union of 4 edge-disjoint Hamiltonian cycles, **each of them square-free**: [`data/decompositions/Q8.json`](../data/decompositions/Q8.json).
- **Found by** `hypercube_squares/decompose.py --n 8`: 29 connectivity cuts, 99 s.
- **Verified** by `verify/check_decomposition.py` (standard library only): every cycle is Hamiltonian and square-free, and together they cover all 1024 edges exactly once.

## Square-free Hamiltonian paths

| n | Square-free Hamiltonian path? | Evidence |
|---|---|---|
| 2 | **no** | A Hamiltonian path of \(Q_2\) has 3 edges, two of them opposite |
| 3–6 | **no** | Not even one path plus disjoint cycles: formula of `hypercube_squares/hampaths.py` (no symmetry breaking) is UNSAT; DRAT proofs checked by drat-trim and cake_lpr |
| 7 | **no** | Same, no symmetry breaking: kissat UNSAT in 71 min (seed 4 of 6 in parallel), binary DRAT proof 4.1 GB verified by drat-trim (53 min) and, as LRAT (11.5 GB), by cake_lpr (10 min). Formula checked by `verify/check_path_formula.py`. Hashes in [CERTIFICATES.md](CERTIFICATES.md) |
| ≥ 8 | **yes** | Delete any edge of a square-free Hamiltonian cycle |

## Minimum number of inscribed squares

Over all Hamiltonian cycles of \(Q_n\):

| n | Gray code | Best found | Exact |
|---|---|---|---|
| 3 | 6 | 6 | 6 |
| 4 | 18 | 12 | 12 |
| 5 | 50 | 16 | **16** (certified: DRAT, drat-trim and cake_lpr) |
| 6 | 130 | 18 | ≥ 2 |
| 7 | 322 | 35 | ≥ 1 |
| 8 | — | 0 | 0 |
| 9 | — | 0 | 0 |
| 10 | — | 0 | 0 |

Values for n = 3, 4 are also checked by brute force. For n = 5 the lower bound is certified: `hypercube_squares/minsquares.py --n 5 --certify 15` shows that the formula G_{5,15} ("a 2-factor with at most 15 inscribed squares", no symmetry breaking) is unsatisfiable, without any connectivity cut, so even 2-factors of Q_5 have at least 16 squares. kissat: 178 s, DRAT proof 472 MB, verified by drat-trim and, as LRAT, by cake_lpr; the formula is checked by `verify/check_minsq_formula.py`. The optimal cycle is in `data/min_squares/Q5.json` (16 squares, `verify/check_cycle.py`). For n = 6 the best cycle found (18 squares, CP-SAT `--minimize`, 540 s) is in `data/min_squares/Q6.json`; the lower bound 2 is CP-SAT's bound at timeout. The value 35 for n = 7 comes from a simulated-annealing search and is not archived here.
