# Methods

## Verifier (`hypercube_squares/verifier.py`)

Vertices are integers \(0..2^n-1\). An edge is stored as `(low, d)`: its direction `d` and its endpoint with bit `d` cleared. Edges `(low, d)` and `(low ^ 1<<e, d)` are opposite sides of a 2-face. Square detection and counting run in \(O(2^n n)\) and return a witness square. Every cycle any tool reports as square-free is re-verified from scratch before it is saved.

## SAT with lazy connectivity (`hypercube_squares/cnf.py`)

- **Encoding.** One variable per edge. Every vertex has degree exactly 2, encoded as "at least 2" (n clauses) plus "at most 2" (all triples). For every 2-face, at most one edge of each opposite pair. Solutions are exactly the square-free 2-factors.
- **Connectivity.** Added lazily. When the solver returns several cycles, each cycle's vertex set \(S\) yields the clause "some edge leaves \(S\)". Every Hamiltonian cycle satisfies all of them.
- **Symmetry breaking** (default): vertex 0 uses edges {0,1} and {0,2}. `--no-symmetry` removes it.
- **Certificates.** `--certify` writes the CNF and the cut sets, runs kissat for a DRAT proof and checks it with drat-trim. `--check` verifies that a CNF file is exactly the encoding plus the recorded cuts.
- **Cube-and-conquer.** `--depth k --shard i/m` fixes the first k edges of the cycle as solver assumptions. Cuts learned on one cube are reused on the next.

```bash
python -m hypercube_squares.cnf --n 8
python -m hypercube_squares.cnf --n 7 --certify --no-symmetry
python -m hypercube_squares.cnf --check results/cnf_Q7_nosym.cnf results/cnf_Q7_nosym_cuts.json --n 7 --no-symmetry
```

## CP-SAT (`hypercube_squares/cpsat.py`)

- **Model.** One literal per directed arc with `AddCircuit`; for every 2-face, at most one edge of each opposite pair. It always applies the valid cut "each dimension is crossed an even number of times, at least twice".
- **`--paper-cuts`** adds the paper's parity balance and the bound of \(2^{n-2}\) edges per dimension. An INFEASIBLE result then depends on those theorems.
- **`--minimize`** minimises the number of inscribed squares instead of forbidding them.
- **Cube-and-conquer** (`--depth`, `--shard`, `--count`). Prefixes are enumerated up to symmetry: start at vertex 0, dimensions labelled in order of first appearance, square-creating prefixes pruned. Results go to a resumable JSONL file.

An INFEASIBLE from CP-SAT is a solver result, not a certificate. Use `hypercube_squares/cnf.py --certify` for that.

## Other modules

| Module | Purpose |
|---|---|
| `hypercube_squares/pairs.py` | Base pairs for the lifting theorem: given C, find D edge-disjoint from C plus three disjoint alternating 8-cycles |
| `hypercube_squares/construction.py` | Lifting theorem: lift a base pair from Q_n to Q_(n+3) and re-verify |
| `hypercube_squares/decompose.py` | Decompositions of Q_n (n even) into n/2 square-free Hamiltonian cycles |
| `hypercube_squares/symmetric.py` | Square-free cycles invariant under a chosen automorphism |

Every module runs as `python -m hypercube_squares.<module> --help`. The scripts in `verify/` import nothing from the package, so they give an independent check of the data.
