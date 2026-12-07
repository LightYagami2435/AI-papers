# Extended resolution for three pigeonhole encodings

[Read the illustrated report (PDF)](docs/pigeonhole_lean_proofs.pdf) · [LaTeX source](docs/pigeonhole_lean_proofs.tex)

For $n+1$ pigeons and $n$ holes, each formalization constructs an extended-resolution refutation. The bounds below count binary resolution steps.

| Encoding | Resolution result | Main Lean declaration |
| --- | --- | --- |
| Standard pairwise | Optimal leading term $n^3/2$, with an additive $O(n^2)$ term | [`PHPER.Finish.pairwisePHP_optimal_leading_coefficient`](PHPEROptimalLeading.lean) |
| 3–4-CNF Sinz | At most $23n^2+o(n^2)$ | [`ChainSinz.coefficient23_explicit`](ChainSinz/Uniform.lean) |
| 3–3-CNF Sinz with Tovey rings | At most $27n^2+o(n^2)$ | [`ChainSinz.Tovey.coefficient27_explicit`](ChainSinz/Tovey/Uniform.lean) |

The two Sinz formalizations share a checker. Their input clauses and all derived resolvents have width at most three. The report explains the finite bounds and how input clauses, gate definitions and resolution steps contribute to the total line count.

## Verify all three proofs

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The toolchain and Mathlib dependency are pinned to Lean 4.29.0-rc6. The default build checks the pairwise proof and both Sinz proofs. The pairwise module prints its axiom audit during compilation. `Audit.lean` prints the audits for the Sinz results.

## Replay the archived 128-hole certificates

```sh
gzip -dc certificates/strict128.txt.gz > /tmp/sinz-strict128.txt
lake env lean --run Replay.lean /tmp/sinz-strict128.txt
gzip -dc certificates/grouped128.txt.gz > /tmp/sinz-grouped128.txt
lake env lean --run Replay.lean --tovey /tmp/sinz-grouped128.txt
```

| Accepted certificate | Input clauses | Extension gates | Resolutions |
| --- | ---: | ---: | ---: |
| 3–4-CNF | 65,536 | 95,100 | 699,540 |
| 3–3-CNF | 130,048 | 95,100 | 764,052 |

The [Sinz proof guide](docs/chain-sinz.md) gives the finite bounds, a module-by-module guide, and instructions for generating smaller certificates.
