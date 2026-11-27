# Certificates

DRAT proofs that \(Q_n\) has no square-free 2-factor, for 3 ≤ n ≤ 7. The formulas have **no symmetry-breaking units**, so each certificate depends only on the formula being the right encoding.

## Regenerate and check

```bash
python -m hypercube_squares.cnf --n 7 --certify --no-symmetry   # writes results/cnf_Q7_nosym.cnf and .drat, runs drat-trim
shasum -a 256 results/cnf_Q7_nosym.cnf               # compare with the table below
```

The formula is deterministic: anyone regenerating it must get the same SHA-256.

## Download the proofs

The formulas, cuts and DRAT proofs are attached to release [v1.0](https://github.com/victorelexpe/inscribed-squares-hypercube/releases/tag/v1.0) as `certificates.tar.xz` (85 MB, 370 MB unpacked; SHA-256 `e0e28afd15ca59825559ef84bded4fa2f628156ec343705f9031b136dccfc5f4`):

```bash
curl -LO https://github.com/victorelexpe/inscribed-squares-hypercube/releases/download/v1.0/certificates.tar.xz
tar -xJf certificates.tar.xz -C results/          # creates results/certificates/
drat-trim results/certificates/cnf_Q7_nosym.cnf results/certificates/cnf_Q7_nosym.drat
```

## Files (SHA-256)

| n | Clauses | kissat | Formula `cnf_Qn_nosym.cnf` | Proof `cnf_Qn_nosym.drat` |
|---|---|---|---|---|
| 3 | 44 | < 0.1 s | `838341117d5c7db2212cbc0185cc257adf373f656b5aea2483c8168c8015bf5b` | `69d6e3f5c0e5faff992111af6c6016d442e196df99346bd85413a49d06bc5ae9` |
| 4 | 176 | < 0.1 s | `fef17909c5e0cdb1c0ddd5d74241d5fda89f97cadeb830b5abcdf8d33a8ce296` | `29b1a27418b80945b9b7e176103a18ea3e16bed7a331b05ef7502f1c3567bda1` |
| 5 | 640 | < 0.1 s | `951295250da29de93a0cccf7204a278623c68eb4465ebc44f546097910775972` | `7786915020156a5cc7e96c66ed88efff6146fbd288f5cd4946b154c9d542be0e` |
| 6 | 2144 | < 0.1 s | `3a925b499d1b599dbf39dd5d040e22f1bcda9f8ad7e6b6d38f3e3ba1311a2e3d` | `9b4f719f2c84fc0cd3f7a407e05217f35ebc16781367bf8401fec48faaa88993` |
| 7 | 6720 | 95 s | `51e57e09fc29bb7f193f14470796c6f28823d88ea9b3a304894aaa5c38e681cd` | `99fb598ad1f4604566aa3b43eeddcafd3c780a6773fc954e03760c24a291325a` |

Counterexamples:
- `data/counterexamples/Q8.json`: `b7c769a58995bbdf4f7b59d9fd7198e16328e7272c996efe0bd3b7919535b06d`
- `data/counterexamples/Q9.json`: `dbf024b5c1d2267e7f3a2d64c407c03c4ef2eab865e6af1d8523961c54ea514e`
- `data/counterexamples/Q10.json`: `34e095f828457f9e441cf3851e1be2fc8d82f324f6e285a356a0d615e0878aa2`

Base pairs (lifting theorem), checked by `verify/check_base_pair.py`:
- `data/base_pairs/Q8.json`: `37a1182c7760154efe93552d4ab44f9fe600e75b1663ed6c3739cedb2acaec55`
- `data/base_pairs/Q9.json`: `0c71e607bfd3809bf8f52b949c32a4c5be002208af17abfd71216d1d9bcf75f1`
- `data/base_pairs/Q10.json`: `766b1c35cfe568d25b92e89bc67bcb8748458fd8a68b54f715bd095452d9e4ef`

Square-free Hamiltonian decomposition, checked by `verify/check_decomposition.py`:
- `data/decompositions/Q8.json`: `bb1556ae3ba6c46fff6f613528e67abb1c6b8c71869d82720c7d513ca127976b`

## Environment

MacBook Pro (Apple M1 Pro), macOS 26.6.2, Python 3.14.3, PySAT 1.9.dev25 (CaDiCaL 1.9.5), OR-Tools 9.15.6755, kissat 4.0.4, drat-trim commit `2e3b2dc`.
