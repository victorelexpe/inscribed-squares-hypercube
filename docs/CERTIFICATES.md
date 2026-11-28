# Certificates

DRAT proofs that \(Q_n\) has no square-free 2-factor, for 3 ≤ n ≤ 7. The formulas have **no symmetry-breaking units**, so each certificate depends only on the formula being the right encoding.

## Regenerate and check

```bash
python -m hypercube_squares.cnf --n 7 --certify --no-symmetry   # writes results/cnf_Q7_nosym.cnf and .drat, runs drat-trim
shasum -a 256 results/cnf_Q7_nosym.cnf               # compare with the table below
```

The formula is deterministic: anyone regenerating it must get the same SHA-256.

## Download the proofs

All certificates are attached to release [v2.0](https://github.com/victorelexpe/inscribed-squares-hypercube/releases/tag/v2.0):

| Asset | Content | SHA-256 |
|---|---|---|
| `certificates.tar.xz` (85 MB) | 2-factors, n = 3..7 (same file as v1.0) | `e0e28afd15ca59825559ef84bded4fa2f628156ec343705f9031b136dccfc5f4` |
| `path_certificates.tar.xz` (0.5 MB) | path formulas n = 3..7, DRAT proofs n = 3..6 | `157edfc2b1f696a7f823eb1ea4131b6c44c4410bb0bb36f579931560964596d6` |
| `paths_Q7.drat.xz` (1.9 GB) | binary DRAT proof, paths in Q_7 (`xz -d` gives the 4.06 GB file below) | `5b999d5a1490a1273a828d584e08803146fc4dbe6218a616c0648ec57aec8dfe` |
| `minsq_certificates.tar.xz` (102 MB) | G_{5,15}, cuts, DRAT proof (minimum 16 for Q_5) | `5cfb09c3fb3a6d220b6bbac2f6886a241183bd2d63fefde55fb3df523d3697b9` |
| `note.pdf` | the note, v2 (Zenodo 10.5281/zenodo.24638273) | `fd3d55e3d4420eb5d2b26d9df2d972dd0c55e718099cbdfb2159e6a461a8f253` |

```bash
curl -LO https://github.com/victorelexpe/inscribed-squares-hypercube/releases/download/v2.0/paths_Q7.drat.xz
xz -d paths_Q7.drat.xz
python -m hypercube_squares.hampaths --n 7 --cnf > paths_Q7.cnf   # or take it from path_certificates.tar.xz
shasum -a 256 paths_Q7.cnf                                     # 956516ee...b1cc
drat-trim paths_Q7.cnf paths_Q7.drat -i -t 400000              # s VERIFIED, ~1 h
```

The formulas, cuts and DRAT proofs are attached to release [v1.0](https://github.com/victorelexpe/inscribed-squares-hypercube/releases/tag/v1.0) as `certificates.tar.xz` (85 MB, 370 MB unpacked; SHA-256 `e0e28afd15ca59825559ef84bded4fa2f628156ec343705f9031b136dccfc5f4`):

```bash
curl -LO https://github.com/victorelexpe/inscribed-squares-hypercube/releases/download/v1.0/certificates.tar.xz
tar -xJf certificates.tar.xz -C results/          # creates results/certificates/
drat-trim results/certificates/cnf_Q7_nosym.cnf results/certificates/cnf_Q7_nosym.drat
```

## Check with a formally verified checker

The same proofs, converted to LRAT, pass [`cake_lpr`](https://github.com/tanyongkiam/cake_lpr) (Tan, Heule, Myreen, TACAS 2021), whose machine code is formally verified. Checked on x86-64 Linux, `cake_lpr` commit `033aad5`, `drat-trim` commit `2e3b2dc`:

```bash
drat-trim results/certificates/cnf_Q7_nosym.cnf results/certificates/cnf_Q7_nosym.drat -L Q7.lrat   # 457 MB LRAT, ~200 s
cake_lpr --CML_HEAP_SIZE=5000 --CML_STACK_SIZE=1500 results/certificates/cnf_Q7_nosym.cnf Q7.lrat  # s VERIFIED UNSAT, ~30 s
```

All five (n = 3..7) give `s VERIFIED UNSAT`.

## Files (SHA-256)

| n | Clauses | kissat | Formula `cnf_Qn_nosym.cnf` | Proof `cnf_Qn_nosym.drat` |
|---|---|---|---|---|
| 3 | 44 | < 0.1 s | `838341117d5c7db2212cbc0185cc257adf373f656b5aea2483c8168c8015bf5b` | `69d6e3f5c0e5faff992111af6c6016d442e196df99346bd85413a49d06bc5ae9` |
| 4 | 176 | < 0.1 s | `fef17909c5e0cdb1c0ddd5d74241d5fda89f97cadeb830b5abcdf8d33a8ce296` | `29b1a27418b80945b9b7e176103a18ea3e16bed7a331b05ef7502f1c3567bda1` |
| 5 | 640 | < 0.1 s | `951295250da29de93a0cccf7204a278623c68eb4465ebc44f546097910775972` | `7786915020156a5cc7e96c66ed88efff6146fbd288f5cd4946b154c9d542be0e` |
| 6 | 2144 | < 0.1 s | `3a925b499d1b599dbf39dd5d040e22f1bcda9f8ad7e6b6d38f3e3ba1311a2e3d` | `9b4f719f2c84fc0cd3f7a407e05217f35ebc16781367bf8401fec48faaa88993` |
| 7 | 6720 | 95 s | `51e57e09fc29bb7f193f14470796c6f28823d88ea9b3a304894aaa5c38e681cd` | `99fb598ad1f4604566aa3b43eeddcafd3c780a6773fc954e03760c24a291325a` |

### Square-free Hamiltonian paths, n = 3..7

No symmetry breaking (no end is fixed). Formula `results/paths_QN.cnf`, checked by `verify/check_path_formula.py N results/paths_QN.cnf`: every square-free Hamiltonian path satisfies it, so its unsatisfiability proves there is none.

- n = 3: `b803e13e5ea9a25c952c4f6f6b4c606b297cb94a886764e8e67eb917d864b5f0`
- n = 4: `372c4e3ec21a2c59108a5def3c66435dbaf71e409b3358934d029ea6a24f2087`
- n = 5: `531960d1dfb611fc7bf0949e7246db6a89d425624c61b927065cce76f04d7f1c`
- n = 6: `fb4dae62deb30fc27f84687884bdd679062f5dd008b45b3811459b6ce8c70a50`
- n = 7: `956516ee59ba4b37b8254f6928752e446616f13f4b433de03531114e66b4b1cc` (832 variables, 10 301 clauses)

For n = 3..6: `python -m hypercube_squares.hampaths --n N --certify`; kissat UNSAT in < 1 s, DRAT proofs verified by drat-trim and cake_lpr (x86-64 Linux).

For n = 7 (MacBook Pro M1 Pro, 28-11-2026; kissat 4.0.4, drat-trim `2e3b2dc`, cake_lpr `033aad5` on ARM64 macOS):

```bash
python -m hypercube_squares.hampaths --n 7 --certify --binary-proof --seed 4
# by hand, the same steps:
kissat -q --seed=4 results/paths_Q7.cnf paths_Q7.drat                     # s UNSATISFIABLE, 4257 s
drat-trim results/paths_Q7.cnf paths_Q7.drat -i -t 400000 -L paths_Q7.lrat  # s VERIFIED, 3193 s
cake_lpr results/paths_Q7.cnf paths_Q7.lrat --CML_HEAP_SIZE=24000 --CML_STACK_SIZE=4000  # s VERIFIED UNSAT, 579 s
```

| File | Size | SHA-256 |
|---|---|---|
| binary DRAT proof (kissat, seed 4) | 4 064 128 739 bytes | `1e0045ae5679fcda011ae4b3eb2c04efe9faed7bf62ce5b54bd026f85821abb6` |
| LRAT proof (drat-trim) | 11 461 686 811 bytes | `27c9c66308635a25dad11113e934fa8e5adedeeae4d7e06eeffe753ae2973924` |

drat-trim: 21 554 537 of 47 329 037 lemmas and 10 174 of 10 301 clauses in the core. Six seeds (1–6) were run in parallel; seed 4 finished first and the others were stopped. With one end fixed at vertex 0 (valid by vertex-transitivity, `--fix-start`) seed 5 of eight finished in 1103 s, but the certificate above does not use it. The proof is attached to release v2.0 (`paths_Q7.drat.xz`). kissat is deterministic for a fixed version, seed and options, so the command above is expected to give the same proof; this has not been re-run.

### Minimum number of inscribed squares, n = 5

No Hamiltonian cycle (not even a 2-factor) of Q_5 has at most 15 inscribed squares. Formula G_{5,15} of `hypercube_squares/minsquares.py` (no symmetry breaking, no connectivity cuts needed), checked by `python verify/check_minsq_formula.py results/minsq_Q5_le15.cnf results/minsq_Q5_le15_cuts.json`.

```bash
python -m hypercube_squares.minsquares --n 5 --certify 15   # kissat UNSAT 178 s, drat-trim s VERIFIED
```

| File | Size | SHA-256 |
|---|---|---|
| `minsq_Q5_le15.cnf` (5584 clauses) | 80 603 bytes | `fd3002989e78e6ca5134ffde63a9748220526e41b5e2601626c50dfaa0d8ac85` |
| `minsq_Q5_le15_cuts.json` (no cuts) | 33 bytes | `56d84b6e6565084cc7c57257e57e2679c40e34e10de650b74da9f5788f4e8fe3` |
| DRAT proof (text) | 471 762 249 bytes | `b2d083cb7dce6679749b07db125987582a3da2cab578f7ea82e2c458ded66831` |

drat-trim (230 s, 3797 of 5584 clauses in core) and cake_lpr on the LRAT (835 MB, 38 s, ARM64 macOS): `s VERIFIED UNSAT`. The proof is attached to release v2.0 (`minsq_certificates.tar.xz`).

Counterexamples:
- `data/counterexamples/Q8.json`: `b7c769a58995bbdf4f7b59d9fd7198e16328e7272c996efe0bd3b7919535b06d`
- `data/counterexamples/Q9.json`: `dbf024b5c1d2267e7f3a2d64c407c03c4ef2eab865e6af1d8523961c54ea514e`
- `data/counterexamples/Q10.json`: `34e095f828457f9e441cf3851e1be2fc8d82f324f6e285a356a0d615e0878aa2`

Base pairs (lifting theorem), checked by `verify/check_base_pair.py`:
- `data/base_pairs/Q8.json`: `82d38d939a1555846d7e604f8bdedc059d63771a63a2a0e55dda2f1cce741dd8`
- `data/base_pairs/Q9.json`: `b366ce9cdbd08ee07a8093c2b9f2f8c710ae3c86abf644ab92f684e405ffeda9`
- `data/base_pairs/Q10.json`: `ae314d91c3a0fd48f0621f4a4a60326cfcf3dadbb2801dc2624ea569eed44a2a`

Square-free Hamiltonian decomposition, checked by `verify/check_decomposition.py`:
- `data/decompositions/Q8.json`: `bb1556ae3ba6c46fff6f613528e67abb1c6b8c71869d82720c7d513ca127976b`

## Environment

MacBook Pro (Apple M1 Pro), macOS 26.6.2, Python 3.14.3, PySAT 1.9.dev25 (CaDiCaL 1.9.5), OR-Tools 9.15.6755, kissat 4.0.4, drat-trim commit `2e3b2dc`.
