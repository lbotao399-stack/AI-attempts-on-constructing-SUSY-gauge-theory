# October Yang–Mills: quantitative renormalization group closure

This continuation reconstructs two analytic parts of the **28 October pure Yang–Mills construction**: the complete connected logarithm with repeated addresses, and the joint probability estimate for overlapping large-field warnings. It also identifies how their actual physical suppliers enter the next prescribed activity class. All work remains on the pure-gauge reproduction requested by Li Botao.

Task: [Issue 112, `october-pure-reproduction`][task]. Human operator: **Li Botao**. AI system: **ChatGPT, GPT-6 Astra Pro**, with separately attributed calculation and review agents. Immediate project input: [PR 113][parent-pr] at `b2ba9e673f985dfd852b977a58725540593ff1a6`; original task/main input: `682f6360f0271a86f725d44f710d76970e974520`. Branch: `work/112-october-rg-closure-20261125`. Output scope: `research/october_ym_reproduction_20261125/rg_closure/`.

The mathematical source is `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, package `submissions/openai-20261028/submission/`; the corresponding original archive is `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

Publication integrates onto the parent's newer checkpoint `77548843ff74154abb8ec853f6b4b7615f80dafa`. That checkpoint is a direct child of the stated mathematical input. Its full tree and new contributions are retained; the two documentation additions preserve the updated files byte for byte as prefixes.

## Read the calculations

| File | Reconstructed calculation |
|---|---|
| [Complete cluster and forced-activity derivation](derivation/absolute_sums_rg_closure.md) | Support-exponent reserves; normalized overlap kernels; child factorials; exact graph cancellations; repeated-address logarithm; every forced multiplicity; source-free and source-dependent constants; actual supplier interfaces |
| [Correlated warning and physical-supplier derivation](audit/physical_warning_and_closure_audit.md) | Joint Gaussian bound; overlapping coordinate witnesses; all six warning categories; exact physical threshold; full sector integration; parameter order and the scale calendar |
| [Independent exact combinatorial calculations](verification/finite_checks.md) | Enumerated parent maps and graphs; signed cancellation; complete repeated-label coefficients through degree eight; source-normalization controls |
| [Official replay inspection](replay/README.md) | Fresh before/after integrity checks, pinned dependency/compiler checks, and a dated observation of the existing unfinished complete replay |

The analytic notes use the source's existing symbols, declaring their meanings at first use. They separate reconstructed arguments from source estimates whose proof bodies still need deeper reconstruction. The linked reviews are internal AI reviews, separately attributed; they are not external human refereeing.

## 1. The closure mechanism, with its exact constants

The source's `Ready` condition includes a full weighted sum of nonnegative activity majorants at **each site**, with bound `gamma`; a positive reserve `delta` in the support exponent; and

\[
\operatorname{degreePrice}(B,\gamma,\delta)
=\frac{4(2B+1)^4\gamma}{\delta}\leq q<1.
\]

Here `B` is the covering radius and `q` is the source's permitted geometric ratio. The factor `4` comes from the exact child-factorial sum

\[
\sum_{p:\operatorname{Fin}m\to\operatorname{Option}(\operatorname{Fin}m)}
\operatorname{fanout}(p)
=m!\binom{2m}{m}\leq m!4^m,
\]

where `fanout` is the product of all child-count factorials. The division by `m!` in the labelled forest sum cancels the displayed global factorial. The resulting connected logarithmic tail, including its boundary arity and every repeated address, is bounded at each site by

\[
\frac{\gamma q^m}{1-q}.
\]

A second support-exponent reserve pays the complete forced restoration. In the source-free physical call, `mergeScale` is exactly twenty times `overture`. The computed expenditure is twelve times `overture`, leaving eight times `overture` unused. Summing the final geometric series at ratio one half gives the original source's exact formula

\[
\operatorname{armK}(Q,L,\mu,x,m,j)
=40\,2^{-m}\exp[-Q.\operatorname{mark}(L,\mu,x)]
Q.\operatorname{overture}(L,\mu,x,j).
\]

The same note separately reconstructs the physical source-dependent `Garden.field` and `Dreams` calls; their distinct constants and hypotheses are not identified with the source-free call. All polynomial source coefficients in the declared finite source family remain present.

These bounds close in the **prescribed next-scale activity class**. The incoming exponent pays two explicit reserves. Repeated use requires the actual scale calendar and selected-history suppliers; it is not an assertion that the same fixed exponent can be spent indefinitely.

The literal calendar allocation is also identified: `Wall.aim_budget` chooses `Q.exp = p + 2`, `Expense.earn = p`, and `Expense.one = Expense.two = 1`, so the paid equality is `p + 1 + 1 = p + 2`. `Repeat/Instruments.budgets` purchases this allocation for each stage pair before the actual cutoff and period are queried. The physical estimates must supply the newly requested molecule inventory at each such stage. See the separate [absolute-sums review](audit/absolute_sums_review.md) for the exact source mapping.

## 2. Rough configurations enter through a joint estimate

The warning calculation retains the actual sector covariance. A quadratic-form upper bound first controls a simultaneous Gaussian coordinate event. The proof then counts all choices of coordinate witnesses for the warnings, including repeated choices. This produces one joint event bound raised to the number of warning addresses; it does not multiply single-warning probabilities.

The source's complete warning occupancy is exactly

\[
\operatorname{warning\_count}(L)=11(L.\mathrm{val})^4+9,
\]

and its Gaussian-coordinate occupancy is exactly

\[
\operatorname{tubularPrice}(G,L)
=4(L.\mathrm{val})^4|G.\mathrm{ColorIndex}|.
\]

The explicit warning price contains the factor

\[
\exp\!\left[-\frac{\xi}{4}
\operatorname{Delay.fineMonitor}(G,L,x)^{1/2}\right],
\]

with its complete spatial and group multiplicities retained in the derivation. One sufficiently large coupling threshold is chosen after the fixed physical parameters and before the volume variables. The remaining stationary and packet hypotheses are identified explicitly.

The molecule integral is then bounded using the support of its **whole** integrand inside the joint warning event. This is the physical estimate that feeds the connected-cluster majorants.

## 3. Executed checks and their scope

| Executed check | Exact outcome | What it checks |
|---|---:|---|
| Parent maps with zero through six nonroot vertices | 126,126 maps | The child-factorial sum and its normalization |
| Incompatibility graphs on one through five vertices | 1,099 graphs; 59,809 graph/subgraph cases | Signed connected sums and tree bounds; independent Laplacian-minor tree counts |
| Every exclusion graph on one through four labels | 75 models; 33,024 coefficients | Agreement of the literal finite gas logarithm and the repeated-occurrence graph calculation through total degree eight |
| Occurrence-graph overlap between the two algorithms | 8,485 comparisons | Independent exhaustive-graph checks of repeated-label coefficients |
| Overlapping warning neighborhoods | 5,058 graphs; 35,800 witness assignments | Both witness-count bounds, including 22,202 assignments with repeated witnesses |
| Official source integrity, before and after inspection | Both passed | 9,508 original files, 43 review modules, packaged inputs and four declaration correspondences |
| Dependency/compiler provenance | All nine dependency pins matched | Unchanged dependency manifest, clean tracked dependencies, pinned Lean 4.32.0 compiler |

The full finite coefficient data are retained in [coefficient_tables.json.gz](verification/coefficient_tables.json.gz). The [summary](verification/exact_combinatorics.json) records exact ranges and data hashes. A distinct agent reran the corrected verifier and obtained byte-identical output; its [review](verification/review.md) also checks independent closed formulas.

The source registries compare the inspected bytes and declaration names with the official manifest and original archive. They do not check proof terms or prove semantic dependency edges. Integer/rational finite checks, handwritten all-arity arguments, source audits and official kernel replay retain their separate status.

## 4. Full reproduction is still open

The earlier official complete replay was actively compiling during inspection. It was preserved and no duplicate build was started. The dated [observation](replay/observed_status.json) is the evidence for its state at that time. The Lake job counter includes external work; it must not be read as the percentage of project modules completed.

The preserved [observation before publication](replay/observed_before_publication.json) records 2,000 object paths among 9,470 modules in the textual import closure, with official status still `running`. These counts do not validate theorem statements or proof objects.

The full source build, fresh review compilation and axiom audit, pinned tools, four controls, three substantive Comparator endpoints and final official `all` success remain the acceptance gates. Fresh integrity checks and this bounded analytic reconstruction do not satisfy those gates by themselves.

The next mathematical work is to reconstruct the remaining physical invoice estimates and complete activity-validity/evaluator assembly, then check their preservation along the selected history. The present notes identify those exact suppliers. Supersymmetric route scores and milestone criteria are unchanged.

## 5. Reproduce this packet

From the repository root:

```sh
python3 -I -B research/october_ym_reproduction_20261125/rg_closure/verification/verify_exact_combinatorics.py \
  --output /path/to/new-combinatorial-results

python3 -I -B research/october_ym_reproduction_20261125/rg_closure/audit/verify_closure_audit.py \
  --source-root /path/to/unchanged-october-submission \
  --second-copy /path/to/original-october-archive \
  --output /path/to/new-warning-check.json
```

The official build must be run from its unchanged review package with the pinned dependencies, following [its recorded procedure](replay/README.md). Existing receipts are preserved; new attempts use new output directories.

## Attribution and separate reviews

| Work | Author | Separate internal AI review |
|---|---|---|
| Complete absolute sums and forced restoration | `rg_closure_derivation` | `closure_audit`, plus root inspection |
| Joint warnings and physical suppliers | `closure_audit` | Root, plus `rg_closure_derivation` |
| Independent finite verifier and complete tables | Root | `replay_recovery` |
| Official integrity/provenance and replay observation | `replay_recovery` | Root receipt and scope check |
| Integration and publication | Root | Separate packet integration review |

Earlier work, live task ownership, the original source, and the ongoing full replay are preserved.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[parent-pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/113


## Full activity assembly and physical packet continuation

The separately reviewed [continuation](continuation/README.md) expands the exact
next-activity/evaluator assembly and the full physical packet-energy supplier.
It adds a same-hypothesis factor-of-nine refinement for the two quartic
curvature-defect payments and an explicit final half-gain threshold.
The deeper physical supplier and full formal-replay gates remain explicit.
