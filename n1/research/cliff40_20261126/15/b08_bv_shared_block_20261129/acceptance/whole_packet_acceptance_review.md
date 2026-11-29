# Acceptance review: shared original block and mass tuning

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/bv_cost_acceptance_36`.
Human operator: Li Botao. Scientific input: PR 222, commit
`e0af6b5b5d20183686d12ec51de5a99071bc8364`, tree
`d0f4f5656202495ba9080183d5d6707f016ca63e`.

**Decision: pass for the stated mathematical scope; zero new completion credit.**
The machine-readable record is `acceptance_decision.json`. It binds the
frozen proofs, their distinct reviews, exact receipts and final README.
This is an internal AI acceptance review. It is not a human referee
report, an external acceptance decision or a formal proof certificate.

## 1. The original acceptance is unchanged

I read the original Map 1.5.0 criteria in
`../inputs/B08_refinement_1_5.md`. Its copied bytes have Git blob
`1628fa0e681cff975e6491bd3547c0bd7790a360`, the unchanged original
acceptance map. The physical prescription is retained from
`../inputs/original_condition.md`, Git blob
`9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`.

For the present prescribed trajectory the unresolved physical goal is

\[
\beta_N=4\log N,\qquad
g_N^2=\frac1{\log N},\qquad
|m_N|\le\frac1{2592},\qquad
\widehat\delta_N(m_N)\ne0,
\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.
\tag{1}
\]

All original regulator and finite-cutoff quantifiers remain. Every
claim must use the same construction, coupling and mass choices.
The determinant exclusion and the small residual must coexist at
the same actual mass. A choice of a generic coupling constant or a
different parameter value does not satisfy this trajectory.

An exact root, uniqueness, a nonzero slope, a full first-period
quadrature, and a global finite quantum master action are not added
requirements. A controlled residual or another complete admissible
existence proof can meet the unchanged criteria. A sign bracket is
one sufficient route, not a mandatory substitute for all other
valid constructions.

## 2. What the frozen proofs establish

### Original separated support and the exact block

The block proof applies to the actual original `N^4` lattice,
`3 | N`, `N>=36`, and `t=N/3`. The complete time-one Majorana slice
is integrated, together with the declared fine gauge variables.
The original thermal seam and both arcs are retained.

Every original source has zero fine Majorana rows. Its conditional
fine source contraction therefore vanishes, and its retained row
is unchanged. The original probe's clover coefficients still depend
on fine gauge links. They remain in the same integral as the fine
Pfaffian and the complete interface polynomial. All six readouts
thus share one four-output blocked odd probe.

The chosen local supersymmetry variation at `t>=12` has disjoint
support from that whole fine integral. Its first-ghost Ward/BV
coefficient passes through this block with the full point-split
cubic term intact. This is a result for the specified local
variation; it does not assert a global finite BV completion.

The inverse, logarithmic Pfaffian, mass-score and local gauge-score
remainders are explicit and uniform on the original mass cap and
compact gauge domain. The first nonconstant fine logarithmic
Pfaffian coefficient is also calculated. None of those coefficients
is identified with an integrated Ward-numerator center. Positivity
of the fine factor does not make the complete retained signed
source density positive.

### Shared source families and the fine/retained join

The comparison proof gives the exact retained degrees and mass
degrees of the common fine vacuum and probe polynomials. It
distinguishes a conditional Gaussian calculation with four probe
right-hand sides from the polynomial contractions required after
fine gauge integration.

The exact shear congruence gives singular-value factors three and
matrix-condition-number factors nine, uniformly in `N`. It also
preserves the full corank in the retained factor. This is a useful
bound on the elimination join. It is not a lower bound for the
physical integrated response determinant.

This acceptance reviewer authored the comparison module. Its
scientific validity is therefore supported here by the distinct
block-agent review `../blocking/review_reuse_conditioning.md`, its
independent four-group replay, and the root's separate review.
This acceptance decision is not represented as a second independent
scientific review of the reviewer's own proof.

### A genuine all-period error bound on the actual trajectory

The source-error theorem uses complementary Pfaffian polynomials,
without an inverse of the full or retained physical matrix. The
bound therefore includes negative masses in the original cap and
all retained kernel strata. Every original source and normalization
term remains in the bounded amplitudes.

For each nonnegative integer `p`, the declared depth is exactly

\[
L_N=\left\lceil5\left[
N^4(6700+192\log\beta_N)+(p+20)\log N\right]\right\rceil,
\qquad\beta_N=4\log N.
\tag{2}
\]

At that depth, both original current-normalized quantities obey

\[
\left|\frac{P}{(Z_Nc_2)^2}
 -\frac{P^{[L_N]}}{(\widehat c_2^{[L_N]})^2}\right|
\le N^{-p},
\tag{3}
\]
\[
\left|\frac{\widehat\delta}{(Z_Nc_2)^2}
 -\frac{\widehat\delta^{[L_N]}}
              {(\widehat c_2^{[L_N]})^2}\right|
\le N^{-p},
\qquad
|\widehat c_2^{[L_N]}-\widehat c_2|<\tfrac12\widehat c_2.
\tag{4}
\]

The finite denominator is an enclosed evaluation of the same
complete physical current. It is not a replacement source or an
unrelated positive scale. Both exact denominators in (3)--(4) are
the original `(Z_N c_2)^2`.

The inherited absolute current lower bound is used with its exact
physical normalization. I independently checked the retained
Pfaffian derivative estimate, source-row constants, complete
product error, denominator variation and noncircular depth
argument, and independently replayed all five exact method groups.
The full replay is byte-identical to its frozen certificate.

For example, the rational logarithm calculation certifies

\[
N=36,\quad p=2,\quad L_N=60560460022,
\quad N^{-p}=\frac1{1296}.
\tag{5}
\]

Equation (5) is an exact depth calculation. The hopping expression
at that depth and the original gauge integral have not been
executed. Equations (3)--(4) are genuine uniform approximation
theorems, rather than a finite-period surrogate. Their centers
still contain unevaluated retained and fine gauge integrals.

### The stronger correlated signed error

The frozen signed proof uses the same complete blocked probe and
both original readouts. Its approximate strip is asymmetric, so the
coherent adjoint is inserted explicitly with the original output
transformation. The second block used for its norm is reflected
onto slice `t-1`; the original unequal unmarked arcs `t-4` and
`N-t-4` are unchanged.

The norm sews two disjoint local blocks in one thermal history.
Its exact double evaluation minus the two single evaluations plus
the exact current is a mixed second difference. The two linear
terms cancel before absolute values. The complementary-Pfaffian
mixed derivative then gives a squared error with the factor
`(7776/10367)^(2L)`, rather than a first-order tail. This auxiliary
norm does not identify the two independent histories in either
physical quadratic target.

I checked the retained-kernel derivative argument, the complete
signed target Gram matrix, the normalization calibration, and the
explicit coefficient inequality

\[
\frac{5625}{N^2}+\frac{540}{N}+\frac{2916}{25}
\le\frac{5625}{1296}+15+\frac{2916}{25}<144.
\]

The same depth (2) consequently yields the joint theorem

\[
\left[
\left|\frac{P}{(Z_Nc_2)^2}
-\frac{P^{[L_N]}}{(\widehat c_2^{[L_N]})^2}\right|^2
+\left|\frac{\widehat\delta}{(Z_Nc_2)^2}
-\frac{\widehat\delta^{[L_N]}}
              {(\widehat c_2^{[L_N]})^2}\right|^2
\right]^{1/2}
\le\frac1{8N^p}.
\tag{5a}
\]

The electric-electric term cancels exactly, leaving the signed
electric-magnetic pairing. Its Gram off-diagonal entry is kept.
Positivity of this complete Gram matrix supplies an upper enclosure;
it always admits the origin and supplies no physical orientation or
determinant exclusion. The signed centers in (5a) remain the same
unevaluated original integrals. The distinct block-agent signed
review also verifies the adjoint sewing, both original arcs and
complete spatial normalization, and its five-group replay is
byte-identical to the frozen signed certificate.

## 3. What the error theorem does not yet supply

The original response determinant may vanish while the complete
current stays positive. Therefore (4), by itself, excludes no
physical determinant zero. Likewise, a small error around an
unevaluated center does not bound the center or the physical
Ward mass.

A concrete sufficient use of the new budget would be to produce
an admissible mass at the actual prescribed coupling and verify,
for a required positive tolerance `eta`,

\[
\left|\frac{P^{[L_N]}}{(\widehat c_2^{[L_N]})^2}\right|
+\frac1{8N^p}
<\frac{\eta}{N}
\left(
\left|\frac{\widehat\delta^{[L_N]}}
              {(\widehat c_2^{[L_N]})^2}\right|-\frac1{8N^p}
\right).
\tag{6}
\]

Then (5a) implies simultaneously `hat delta != 0` and
`N |P/hat delta| < eta`. A family of such bounds with tolerances
tending to zero, respecting every original cutoff requirement,
would be a valid controlled-residual route. Equation (6) is not a
new mandatory criterion. No evaluated center satisfying it has
been supplied by this packet.

All products still integrate two independent thermal histories;
squaring the residual keeps four. A common scalar independent of
the gauge and source variables cancels in the common ratios.
A field-dependent fine Pfaffian response does not cancel on that
ground and retains the complete connected source and normalization
contacts. Neither fixed-field signs nor the conditional
generic-parameter theorem are physical endpoint evidence here.

The raw finite-depth Ward identity holds for every depth by
support and integration by parts. Its normalized version is
asserted only where the finite partition function is nonzero.
Consequently the identity itself neither certifies sufficient
approximation accuracy nor selects a tuned mass.

## 4. Verification scope and frozen summary

The four frozen scientific modules contain exactly

\[
5+4+5+5=19
\]

scientific method groups: five for the original separated block,
four for source reuse and conditioning, five for the complete
current-normalized error, and five for the correlated signed error.
The block and signed checkers each have one additional
input-provenance group. Replaying a group does not create another
scientific group.

The original-period support and directional-operator checks apply
to the original spatial cycles. The small Grassmann calculations
are explicitly auxiliary exact algebra checks. Neither type is
a full original Wilson gauge quadrature. No elapsed time from
them is promoted to a physical cost or a BV speedup.

I read the frozen signed proof and both distinct signed reviews,
including their explicit adjoint sewing and original arc analysis.
The root and block-agent signed replays match the entire frozen
five-group certificate. Those reviews and receipts are bound in
the machine-readable decision.

The final `README.md`, SHA256
`24d58b398a3d6661a3be78ad04a08e2b4dae4cea711e055ed61be6e9dc78fd5c`,
accurately distinguishes the true all-period error theorem from
the unevaluated signed centers. Its finite-depth mass response and
invertible-chart solve qualifiers match the proofs. It reports the
nineteen scientific groups without counting provenance or replays
as additional science. It makes no physical speedup or tuned-family
claim and retains score `1011/25`.

The packet verifier was inspected for scope: it checks immutable
file bytes, original input identities, signed review bindings and,
when requested, exact independent process outputs. Its successful
execution does not certify a physical gauge integral. Publication
preservation and tested-head GitHub validation are a separate later
audit; neither is preclaimed by this acceptance decision.

## 5. Application of the unchanged rubric

| Leaf | Existing weight | Scientific decision |
|---|---:|---|
| B08.3.1 | `1/100` | Previously complete; unchanged |
| B08.3.2 | `1/100` | Previously complete; unchanged |
| B08.3.3 | `4/100` | No actual integrated negative endpoint or complete alternative existence proof |
| B08.3.4 | `4/100` | No actual integrated positive endpoint or complete alternative existence proof |
| B08.3.5 | `8/100` | No admissible common tuned family or sufficient controlled physical residual |
| B08.3.6 | `2/100` | Previously credited complete-current supplier; no duplicate award |

The new all-period error theorems are mathematical progress, but no
unfinished leaf is discharged by their currently unevaluated centers.
The unchanged rubric grants no partial-leaf increment for them. The
scientific completion credit is therefore

\[
\Delta\mathrm{score}=0,\qquad
\mathrm{score}=\frac{1011}{25}=40.44,
\qquad
40.45\text{ is not reached}.
\tag{7}
\]

This decision does not condition acceptance on an exact root, on
uniqueness, or on solving a global BV quantum master equation that
the original rubric does not require. It leaves the original ledger,
acceptance map, earlier proof packets and independent PR 221 work
unchanged; remote preservation is checked in the later publication
audit rather than inferred from the scientific result.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/bv_cost_acceptance_36`.
