# Shared one-slice BV block: complete signed error on the original trajectory

Human operator: Li Botao. AI system: ChatGPT, GPT-6 Astra Pro.
Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149),
task `cliff40-15`, original Wilson–Majorana B08.3.
Input [PR 222](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/222),
commit `e0af6b5b5d20183686d12ec51de5a99071bc8364`,
tree `d0f4f5656202495ba9080183d5d6707f016ca63e`.

**Result:** an explicit common error bound for both original signed,
current-normalized quantities after the complete one-slice block,
uniform on the prescribed regulator family and coupling. The common
probe gives a second-order cancellation in its squared error. The
actual signed centers remain unevaluated; there is no determinant
exclusion at a small-residual mass and no tuned family. Completion
credit is zero and the reviewed score remains `1011/25=40.44`.

The output belongs only to `work/149-bv-shared-block-20261129`, explicitly
stacked on `work/149-bv-ward-20261129`. PR 221 is independent. No ledger,
acceptance, old proof packet, or parallel branch is changed.

## 1. The unchanged physical target

Keep the complete original SU(2) Wilson–Majorana measure, all compact
links and all spinor/color variables, the oriented Pfaffian, original
source ordering, antiperiodic time and thermal arcs. The parameters are

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le\frac1{2592},\qquad
g_N^2=\frac1{\log N},\qquad\beta_N=4\log N.
\tag{1}
\]

The hatted quantities are unnormalized original amplitudes, so

\[
\widehat c_2=Z_Nc_2>0,\qquad
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2
                       -\widehat c_2\widehat\tau_1.
\tag{2}
\]

Both values are normalized by the same **original** square
`(Z_N c_2)^2`. Each product in (2) integrates two independent full
histories; a squared residual retains four. The unchanged tuning
condition requires one common admissible sequence with

\[
\widehat\delta_N(m_N)\ne0,
\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.
\tag{3}
\]

This packet proves an evaluation-error theorem for (2). It does not
prove (3), an actual endpoint sign, a fixed-coupling bracket, a numerical
speedup, or a global finite quantum master completion.

## 2. Exact block and local first-ghost coefficient

The [separated-support calculation](blocking/separated_support_and_fine_locality.md)
integrates the entire time-one Majorana slice and the declared fine
gauge variables, with `V=U_(0,0) U_(1,0)` and `W=U_(1,0)`. The
original source fermions occur at times zero, `t`, and `t-1,t+1`.
Their fine rows are exactly zero. In the inherited source-block notation,

\[
F_{sf}=0,\qquad K_{12}=0,\qquad R_s=F_{sr}.
\tag{4}
\]

The probe clover still depends on fine links. All six original readouts
therefore share the same four-output odd polynomial obtained by the
complete fine integration of

\[
e^{-S_{W,f}/g_N^2}
\frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}
e^{\lambda_r^TA_{rf}A_{ff}^{-1}A_{fr}\lambda_r/2}\chi(0)^T.
\tag{5}
\]

Every coefficient in (5) remains correlated with the full fine gauge
weight. The resulting object is generally non-Gaussian. Its odd
Grassmann degree is at most `12N^3+1`; its coefficient at degree
`2r+1` has bare-mass degree at most `6N^3-r`, with `0<=r<=6N^3`.

The local ghost at `t>=12` acts on none of the fine data or boundary
source in (5). It follows that the exact block and each finite
evaluation used below obey the same raw first-ghost coefficient,

\[
\widehat s_i^{[L]}+\widehat b_i^{[L]}+m\widehat c_i^{[L]}=0,
\qquad i=1,2.
\tag{6}
\]

The full cubic term is retained in `hat b_i^[L]`. All other source,
mass, gauge and normalization contacts remain; the exact mass
response is the original connected insertion. Finite-depth scores
use the complete differentiated finite series and its boundary terms.
Equation (6) is an
unconditional statement for raw amplitudes. A normalized finite Ward
identity additionally requires a nonzero finite partition. The two
current-normalized values below need no such partition assumption.
Equation (6) holds at every depth and is not an accuracy test or a mass
tuning condition.

## 3. From the fine remainder to the full physical current

Write `H` for the original three-direction spatial hopping sum on the
fine slice. The exact fine Wilson matrix and norm bounds are

\[
D_{ff}=(4+m)I-H,\qquad
\|H\|\le3,\qquad
\|D_{rf}\|=\|D_{fr}\|=1,
\qquad
\|D_{ff}^{-1}\|\le\frac{2592}{2591}.
\tag{7}
\]

The finite evaluation at depth `L` uses the complete first `L` inverse
terms and the logarithmic Pfaffian terms of degree below `L`:

\[
(D_{ff}^{-1})^{[L]}
=\sum_{j=0}^{L-1}\frac{H^j}{(4+m)^{j+1}},
\tag{8}
\]
\[
\left(\frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}\right)^{[L]}
=(4+m)^{6N^3}
\exp\!\left[-\frac12\sum_{j=1}^{L-1}
       \frac{\operatorname{Tr}H^j}{j(4+m)^j}\right].
\tag{9}
\]

The full tails are enclosed in the exact equality. No retained or fine
gauge integral is declared evaluated by (8)–(9). The first gauge-dependent
fine coefficient is exactly

\[
\operatorname{Tr}H^4=-4\sum_{p\ {m spatial}}\operatorname{tr}_{\rm adj}U_p,
\qquad
\log\frac{\operatorname{Pf}(C_fD_{ff})}
 {(4+m)^{6N^3}\operatorname{Pf}C_f}
=\frac{\sum_p\operatorname{tr}_{\rm adj}U_p}{2(4+m)^4}
-\frac12\sum_{j=5}^{\infty}\frac{\operatorname{Tr}H^j}{j(4+m)^j}.
\tag{10}
\]

The scalar `(4+m)^(6N^3)` cancels from both ratios in (2). The
field-dependent loop sum and all of its contacts remain.

The [complete source-error proof](source_error/full_berezin_current_normalized_error.md)
uses the full two-source complementary Pfaffian polynomial. It remains
valid at every retained kernel stratum. Its source-row bound, including
all spinor outputs and the original clovers, gives for each of the six
raw amplitudes

\[
|\widehat a|\le576N^2 10^{6N^4},
\qquad
|\widehat a-\widehat a^{[L]}|
\le576N^2 10^{6N^4}\,6N^4
       \left(\frac{7776}{10367}\right)^L,
\tag{11}
\]

when the explicit fine log-tail is at most one. The inherited current
lower bound, with its unchanged physical normalization, is

\[
\widehat c_2\ge
N^{-3}e^{-2200N^4}\beta_N^{-64N^4}.
\tag{12}
\]

For any nonnegative integer `p`, choose the explicit integer depth

\[
\boxed{
L_N=\left\lceil5\left[
N^4(6700+192\log\beta_N)+(p+20)\log N
\right]\right\rceil,
\qquad\beta_N=4\log N.}
\tag{13}
\]

The proof verifies the tail assumption without a bootstrap and proves
that `hat c_2^[L_N]` differs from the original `hat c_2` by less than
half its value. Each of the two current-normalized errors is bounded
by `N^(-p)`, with all product and common-denominator errors included.

The rational logarithm checker obtains these exact depths:

| `N` | `p` | `L_N` |
|---:|---:|---:|
| 36 | 0 | 60560459986 |
| 36 | 2 | 60560460022 |
| 39 | 2 | 83462800143 |
| 72 | 2 | 973529335627 |
| 144 | 4 | 15638472797424 |

These are certified integer bounds. The sums at those depths and the
physical gauge integrals have not been executed. At `N=36,p=2`, the
fine-only operator estimate needs depth 75; controlling the complete
current-normalized quantity by the displayed absolute bounds needs
the much larger depth in the table. This distinction is essential.

## 4. Correlated error from the same complete blocked probe

The [signed calculation](signed/shared_signed_current_error.md) uses
the inherited complete physical columns, the original two spinor
readouts and the same width-four strips. Their unmarked arc lengths
are `t-4` and `N-t-4`. At the first allowed period they are 8 and 20.

The finite probe mark is asymmetric. Its adjoint is therefore inserted
explicitly with the original `-C gamma_0` output transformation. Its
norm sews the original block at slice one with its reflected block at
slice `t-1`. The complete squared probe error is the signed combination
of the double evaluation, the two single evaluations and the exact
current. The linear terms cancel before taking absolute values.

For the estimate only, let `M` and `h` denote the displayed upper and
lower bounds in (11) and (12). The squared physical column error is
bounded by

\[
144N^8\frac Mh
\left(\frac{7776}{10367}\right)^{2L}.
\tag{14}
\]

The full common probe is then normalized by the same computed
`hat c_2^[L]`. The two antisymmetric target tensors retain two independent
histories. Their Gram matrix keeps its signed off-diagonal term, and the
electric-electric contribution cancels exactly before the bound.
Combining (13)–(14) gives the stronger joint estimate

\[
\boxed{
\left[
\left|\frac{P}{(Z_Nc_2)^2}
 -\frac{P^{[L_N]}}{(\widehat c_2^{[L_N]})^2}\right|^2
+\left|\frac{\widehat\delta}{(Z_Nc_2)^2}
 -\frac{\widehat\delta^{[L_N]}}
 { (\widehat c_2^{[L_N]})^2}\right|^2
\right]^{1/2}
\le\frac1{8N^p}.}
\tag{15}
\]

This theorem holds at every original mass in (1) and at the actual
prescribed coupling. It bounds the error about the still-unevaluated
signed centers; it does not bound those centers by zero. The positive
Gram matrix always admits the origin and supplies no determinant
exclusion on its own. The reflected auxiliary block is used only to
estimate the original source error; it changes neither target in (2).

## 5. Comparison with direct Ward on this identical block

The [reuse and conditioning calculation](comparison/original_block_reuse_and_conditioning.md)
gives the exact common work. At fixed complete gauge links on an
invertible retained-matrix chart, both formulations can share one
fine factorization, one retained
factorization, four probe right-hand sides, twelve combined sink rows
and forty-eight covariance entries. The complete cubic check and
connected mass response require their additional source families on
both routes. After fine gauge integration, both routes have the same
non-Gaussian probe polynomial; the conditional four-solve count does
not evaluate that polynomial.

At `N=36`, the complete fine, retained and original fermion dimensions
are respectively

\[
559872,\qquad19595520,\qquad20155392.
\tag{16}
\]

The exact skew Schur factorization has two inverse-bounded shear
factors of norm below `sqrt(3)`. Consequently every ordered singular
value of the full matrix and of its fine/retained block diagonal
differs by at most a factor three, and their invertible condition
numbers differ by at most a factor nine. The retained corank is exactly
the full corank. This bounds the conditioning of the join, not the
integrated response determinant in (2). The finite fixture equality
and shared work supply no speedup claim.

## 6. Verification, review and remaining acceptance

The local checkers verify exact method statements; their frozen
receipts identify every group and its scope. The scientific group count
is exactly `5+4+5+5=19`: five for the block, four for the comparison,
five for the complete current error and five for the signed error.
The two source-provenance groups and repeated executions are separate.
No original gauge integral was evaluated and no formal proof build
was executed.

The [root block/comparison review](reviews/root_block_and_comparison_review.md),
the [separate complete-error review](comparison/independent_complete_source_error_review.md),
the [root signed-error review](reviews/root_signed_error_review.md),
and the [separate reflected-block review](blocking/review_shared_signed_error.md)
bind their exact reviewed bytes. They are internal AI analytic reviews,
not external human refereeing. The separate
[acceptance review](acceptance/whole_packet_acceptance_review.md) applies
the entire unchanged rubric; the final decision is recorded in
[acceptance_decision.json](acceptance/acceptance_decision.json).

Reproduce the frozen packet with

```sh
python3 -I -B verify_packet.py --replay
```

The required arithmetic dependency is `sympy==1.14.0`. The packet
verifier checks its complete inventory, original input blobs, signed
review bindings and actual deterministic replay outputs. The dedicated
GitHub workflow checks the published head. Coordination CI has its
separate registry/provenance scope and awards no scientific credit.

To use (15) for the remaining physical task, one must determine an
actual center at an admissible mass, enclose its determinant away from
zero, and show that the numerator bound plus this common error is
small enough relative to that same determinant on the required
sequence. The acceptance review writes a sufficient inequality
explicitly. No center meeting it is supplied here. B08.3.3–B08.3.5
remain open, B08.3.6 is not credited again, and (3) remains unproved.

The first unresolved calculation is therefore the orientation and
size of the complete correlated signed center, with a determinant
margin at the same mass. Another reduction is useful only if it
actually advances that calculation beyond the common error theorem.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
