# Lean proofs for the grouped 3–3-CNF and original Chain/Sinz pigeonhole encodings

## Grouped Tovey encoding

For every positive number $n$ of holes, Lean proves that the grouped 3–3-CNF for $n+1$ pigeons has an extended-resolution refutation with resolution leading coefficient at most **27**. Every input clause and every intermediate resolvent has width at most three. Each input variable belongs to at most three input clauses. The implication rings use binary clauses.

Write $S=n\max(n-2,0)$ for the number of split thresholds and $M=n(1+\lfloor\log_2 n\rfloor)^3$. The input has exactly $4n^2+4S$ distinct clauses and $3n^2+n-1+3S$ variables that actually occur. For $n\ge2$ these counts are $8n^2-8n$ and $6n^2-5n-1$, respectively. For one hole the input has four clauses and three variables.

| Quantity | Bound for each positive $n$ | Quadratic leading coefficient |
|---|---|---:|
| Strict binary resolutions $R$ | $23n^2+4S+1323M$ | 27 |
| Fresh binary AND gates $E$ | $2n^2+120M$ | 2 |
| All lines, including the full input and three defining clauses per gate | $33n^2+8S+1683M$ | 41 |

All the following declarations are in the namespace `ChainSinz.Tovey`. The hypothesis on a proof in `lift_certificate` is acceptance by the original numbered checker. The finite and asymptotic bounds are unconditional theorems about one certificate family for all positive sizes.

| Lean declaration | Statement |
|---|---|
| `variables_card`, `formula_card`, `formula_width`, `formula_occurrences` | Exact input size, clause width and variable occurrence bound |
| `representative_inputs` | At most $4S$ strict resolutions recover the original input clauses or stronger subclauses |
| `lift_certificate` | Every accepted strict original certificate gives an accepted grouped certificate with the same ordered gate definitions after renumbering and at most $4S$ additional resolutions |
| `derives`, `formula_unsat` | Acceptance yields an ER derivation of the empty clause, and the grouped input is unsatisfiable |
| `finite_bounds`, `coefficient27_explicit`, `coefficient27_eventually` | Finite bounds above, their simplified quadratic bounds, and their asymptotic interpretation |

At each interior vertical threshold, the incoming order edge uses $a$, the positive placement uses $p$, the negative placement uses $q$, and the outgoing order edge uses $b$. The four input clauses form the cycle $a\to p\to q\to b\to a$. The original variable number is retained for $p$.

The formal proof first derives $p\to b$ from two ring clauses. It uses that implication to move the outgoing order edge to $p$, and uses $p\to q$ to move the negative placement occurrence to $\neg p$. A second pass uses $a\to p$ to finish the incoming order edges. This ordering also handles an edge shared by two split thresholds. Afterward the original resolution DAG can reuse the recovered clauses and the same gate definitions. Extension IDs move above the new input variables. For $n=1,2$ the formulas coincide and the transfer incurs zero additional resolutions.

### Check the grouped proof

From the package directory with the pinned toolchain and dependencies available, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
gzip -dc certificates/grouped128.txt.gz > /tmp/chain-sinz-grouped128.txt
lake env lean --run Replay.lean --tovey /tmp/chain-sinz-grouped128.txt
```

The archived strict trace gives

```
accepted n=128 inputs=130048 gates=95100 resolutions=764052
```

The corresponding original trace uses 699,540 resolutions. Their difference is $64{,}512=4S$. To generate and independently replay a fresh grouped example, run

```sh
python3 reference/rank_check.py 5 --strict --trace /tmp/original-five.json.gz
python3 reference/tovey/proof.py /tmp/original-five.json.gz /tmp/grouped-five.json.gz --mode grouped
python3 tools/convert.py /tmp/grouped-five.json.gz /tmp/grouped-five.txt
lake env lean --run Replay.lean --tovey /tmp/grouped-five.txt
```

The checker and the existence theorem are written in Lean. The Python scripts generate concrete examples outside the trusted proof. The main grouped theorem is in `ChainSinz/Tovey/Uniform.lean`.

## Original 3–4-CNF result

Lean proves that the original Chain/Sinz encoding of $n+1$ pigeons in $n$ holes has a strict width-three extended-resolution refutation with resolution leading coefficient at most **23**. The statement holds for **every positive integer** $n$. The public theorems are `ChainSinz.coefficient23` and `ChainSinz.coefficient23_explicit` in `ChainSinz/Uniform.lean`.

## The certificate bound

Set $L=1+\lfloor\log_2 n\rfloor$ and $M=nL^3$. Lean constructs an existence proof for a single certificate family satisfying all four conclusions for each $n>0$.

| Quantity | Verified bound |
|---|---|
| Acceptance | `(gen n).check n = true` |
| Binary resolution instructions $R$ | $23n^2+1323M$ |
| Fresh binary AND gates $E$ | $2n^2+120M$ |
| Input clauses, gate axioms and resolutions together | $33n^2+1683M$ |

Each resolution references two earlier clauses. The checker recomputes the resolvent, checks width at most three, rejects complementary pairs in it and requires the final clause to be empty. Each signed-input AND contributes three axioms. The certificate family is chosen noncomputably in Lean. The archive also provides an executable checker, a reference Python generator and example traces.

`ChainSinz.coefficient23_eventually` in `ChainSinz/Asymptotic.lean` verifies the asymptotic interpretation. For each positive integer $k$, all sufficiently large instances in the same family satisfy $R/n^2\le23+1/k$, $E/n^2\le2+1/k$, and $T/n^2\le33+1/k$.

The input has $4n^2$ emitted clauses. Its three banks of variable numbers have combined size $3n^2+n-1$. The top and bottom vertical wires and the first and last horizontal wires are constants. Input simplification removes satisfied clauses and deletes false literals. The formal degree bound counts the distinct input clauses containing either polarity of each variable.

## Checked results

| Result | Lean declarations |
|---|---|
| The actual numbered input is unsatisfiable for every positive $n$, has width at most three, and each variable occurs in at most four clauses | `formula_unsat`, `formula_width`, `formula_occurrences` |
| Exact emitted input length and size of the original variable namespace | `inputs_length`, `base_count` |
| Every accepted certificate yields an ER derivation of the empty clause. Each checked instruction adds exactly one legal strict-width line | `Certificate.derives`, `replay_spec` |
| Resolution macros survive specialization to signed wires, constants, coincident wires and previously available stronger subclauses | `Specialization.specialize_replay` |
| All forward halving passes, including the duplicated endpoint, are derived from the numbered input edges and the chosen gate definitions | `input_edges`, `tableAnd`, `Stages.forward_all` |
| The depth-first return reuses its guard only after the first child closes. It carries earlier selector implications to padded children | `physicalLeaf`, `ReturnTree.close`, `History.reject` |
| Filtering repeated endpoints from the complete forward histories returns each of the original rows once in order | `Labels.initial_rows`, `Labels.history_count` |
| A history-specific threshold can be read through one shared selector. A depth-$d$ lookup with its gate clauses and branch commitments costs at most $(4d+6)2^d-6$ resolutions | `mux_projections`, `Lookup.compile` |
| Two aligned comparator runs transport forward and backward order. Guarded forward transport uses at most 18 resolutions per comparator and two auxiliary ANDs supplied by the gate bank | `Network.transport`, `GuardSchedule.transport` |
| For wired odd–even merge circuits, the recursive shifted comparison supplies the two-position implication required for sortedness. Each wired dyadic sorter has a syntactic strict-width sortedness certificate | `OddEven.shifted`, `OddEven.sorted_network` |
| With $2^L$ lanes, sortedness costs at most $512M$ resolutions per sorter. For genuine histories with their rank bounds and a covering prefix, the terminal scans cost at most $7(n+1)$ | `OddEven.padded_sort_certificate`, `terminal_rank_scan` |
| An assembled DAG is truncated at its first empty clause and serialized with every earlier-parent reference and resolution count preserved | `assemble`, `serialize`, `coefficient23_of_rank_interface` |

The archive includes the previously developed ER semantics in `ResolutionBasics.lean`. The unsplit grid implication used by the semantic proof comes from `ChainPHP.grid_unsat` in `ToveyCore.lean`. The certificate input itself is generated by `ChainSinz/Grid.lean`.

## Where 23 enters the formal proof

Let $H$ be the sum of the successive half-heights starting with $n+1$ intervals and let $s$ be the number of halving stages. Lean proves $s=L$ and $H\le n+s$. The forward phase takes at most $12nH+4ns$ resolutions. The return phase takes at most $7n$ per fork plus $4n$ per physical row. Guard propagation and padding rejection are charged separately. Given a return tree with at most $H$ forks and $n+1$ real leaves, the dense resolution budget is

$$
19nH+4ns+4n(n+1)\le 23n^2+27M.
$$

The two dense select gates per cell use $2n(H+s)\le 2n^2+4M$ gate slots. The complete bank uses at most another $116M$ slots.

## Closing the rank and history proof

At each bisection, a chronological history records its first physical rank $A$ and its number $t$ of live intervals. Splitting at half-height $k$ gives children $(A,\min(t,k))$ and $(A+\min(t,k),t-k)$. One shared selector looks up the midpoint threshold at rank $A+\min(t,k)$ under the current history. Four guarded comparisons between sorted endpoints pass the two favorable rank bounds to both children. The extra sorts and comparisons lie within the lower-order allowance.

At the last stage the histories partition $[0,n+1]$ into intervals of length zero or one. Both terminal boundaries are sorted. A prefix scan over the history guards proves the reverse implication at each rank. Running the paired sorter proof backwards yields flatness in the original terminal lanes. A zero-length interval yields a unit clause excluding its guard because its required lower and excluded upper rank coincide.

The return proof splits each surviving interval back into its earlier rows. On a padded branch, every complete selector history either has a refuted guard or conflicts with a signed selector on that branch. Lean uses these clauses to exclude the branch. Summing over each level proves that the return tree has at most $n+1$ physical leaves and $H$ forks, including at sizes between powers of two.

| Resolution allowance | Verified upper bound |
|---|---|
| Endpoint rank propagation over all stages | $192M$ |
| Terminal sorting, prefix coverage, flatness and padding units | $1092M$ |
| Return guards and padded-branch rejection | $12M$ |
| Dense allowance beyond $23n^2$ | $27M$ |
| Total allowance beyond $23n^2$ | $1323M$ |

The formal entry points for these steps are `Bank.physical_gate_budget`, `Bank.physical_endpoint_ranks`, `Bank.terminal_flat`, `Bank.forest_close` and `Bank.uniformRank`. The top-level bound counts serialized checker instructions. It allows shared references, constant wires, and coincident wires introduced by padding.

## Reproduce

The project pins Lean 4.29.0-rc6 and its matching mathlib revision. In a fresh checkout with Elan, Lake and network access for the pinned dependencies, run these commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
gzip -dc certificates/strict128.txt.gz > /tmp/chain-sinz-strict128.txt
lake env lean --run Replay.lean /tmp/chain-sinz-strict128.txt
```

The default build includes kernel-checked full examples at one and two holes, with counts $(R,E)=(3,0)$ and $(64,12)$. The last command evaluates the same checker on the larger archived certificate. Its output is

```
accepted n=128 inputs=65536 gates=95100 resolutions=699540
```

The executable checker also accepted $(R,E)=(419,72)$ for three holes and $(1733,268)$ for five. It rejected traces with a future gate operand and an out-of-range parent. The 128-hole certificate is an archived optimized strict witness. The reference generator can supply other instances, which may have different counts.

```sh
python3 reference/rank_check.py 5 --strict --trace /tmp/chain-sinz-five.json.gz
python3 tools/convert.py /tmp/chain-sinz-five.json.gz /tmp/chain-sinz-five.txt
lake env lean --run Replay.lean /tmp/chain-sinz-five.txt
```

The normalized text format has a header with the number of holes, gates and resolutions. The next lines give two signed DIMACS operands per gate, then two zero-based earlier parent indices and a signed pivot per resolution. The checker regenerates the ordered input, constructs the gate definitions, computes all resolvents and requires an empty final clause. The Python converter and generator are outside the trusted proof.
