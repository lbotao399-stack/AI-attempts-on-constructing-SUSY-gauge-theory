# Distinct acceptance review of the connected Ward packet

29 November 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/connected_acceptance`.
Task `cliff40-15`, Issue 149, Wilson--Majorana B08.3.

This reviewer did not author any of the four scientific proofs or their
verifiers. I independently read the proofs and their original source
definitions, replayed the finite calculations, and compared the results
with the complete unchanged acceptance. This is a separately tasked
internal AI review, not external human refereeing or formal verification.
Review requests corrected a kernel-formula separator and clarified the
README's inherited-conditioning statement; no new theorem was supplied
by this reviewer to obtain acceptance.

## Decision

**Accept the four results at their explicitly bounded scopes. No open
scored leaf is completed; the additional scientific credit is zero.**

\[
\frac{1011}{25}+0=40.44,
\qquad
\frac{4049}{100}-\frac{1011}{25}=\frac1{20}.
\]

The packet proves an exact kernel representation of the native ordered
electric remainder, an exactly evaluated complete connected Haar
pairing, a signed coupling-average estimate, and nonpositivity of the
actual current-inserted gauge functional. It does not prove a direct
relative bound for the native remainder at the prescribed coupling.
It does not orient the complete physical mass numerator or construct
an admissible tuned mass sequence. The requested 40.49 is not reached.

## 1. Input, ownership and protected scope

Scientific input is PR 166 commit
`2ba2f6970e4f4ab87f25911f5f1dcb94287b9151`, tree
`36706dd80a25bc746d3040e3a9e96902b50e7b57`.
I read the main coordination instructions supplied for this task and
the live Issue 149 and its comments. The issue was open and assigned
to `lbotao399-stack`. This review does not claim a new human owner.

The intended separate task branch is
`work/149-connected-ward-20261129`, stacked on the PR 166 parent branch.
The new scientific files are confined to
`n1/research/cliff40_20261126/15/b08_connected_ward_20261129/`.
The parallel PR 206 head is
`926790a20b0a4c34694dc5d56a027a00891b66a7`; none of its mass-response
results is used as an input. This reviewer writes only the two files
in this packet's `reviews/` directory and changes no shared metadata,
proof, scoring file or remote branch.

The local repository is a restored subset. Therefore this analytic
review does not pretend that a local whole-tree Git preservation
comparison was possible. Publication provenance and complete output-tree
preservation are separate checks on the actual submitted commit.

## 2. Unchanged acceptance read directly

I retrieved the following immutable blobs and independently checked
their path-to-blob mapping at the scientific input using GitHub's
repository contents endpoint:

| Original acceptance object | Git blob |
|---|---|
| `n1/milestones/ledger.json` | `907edb7ca9bf348b5ca547bb87503470527a657d` |
| `n1/milestones/B08_refinement_1_5.md` | `1628fa0e681cff975e6491bd3547c0bd7790a360` |
| `n1/milestones/workflow.md` | `7586399206bc99972c833f4201fedf31ccc46831` |
| Both milestone and coordination assessment copies | `378c320d152b09b8a3c6e5e20277fe6c76e2510b` |
| `n1/milestones/obstructions.md` | `4e008553e54a4c08b4bd954c8d611ed60b26c4ab` |

The assessment is map 1.5.0, with Wilson score exactly `1011/25`.
I read original B08, every B08.3 parent and leaf clause, the common
construction witness and conjunction, and the separate B08.4--B08.5
boundaries. The original B08.3 requirement is actual physical tuning
at every required regulator and the same specified coupling, either
by admissible exact roots or quantitatively sufficient regular residuals.
For the Wilson sequence the residual has its original factor `N`.

Endpoint signs are one allowed existence method. A complete alternative
controlled-residual proof remains admissible and can discharge the
children under their existing alternative-proof clauses. This review
adds no requirement of uniqueness, a nonzero tuning slope, bounded
mixing, a spectral gap, a particular norm argument, or an exact root
at every cutoff. The separate trajectory compatibility and critical
source/locality obligations are not imported into B08.3.

All actual-sign and tuning claims must nevertheless use the same
declared construction, required regulator set, coupling data and ordered
search intervals. A fixed positive `K_0`, if used, cannot be chosen
independently for the two signs or decreased with the cutoff. An
unspecified coupling supplied by averaging is not the prescribed
`beta_N=4 log N`.

| Existing leaf | Weight | Input state | Result of this packet |
|---|---:|---|---|
| B08.3.1, complete singularity and residual geometry | `1/100` | Complete | Imported prior credit; no second award. |
| B08.3.2, strict complete electric/magnetic responses | `1/100` | Complete | Imported prior credit; no second award. |
| B08.3.3, negative complete physical numerator | `4/100` | Open | No sign or usable strict margin on the actual required lower sides. |
| B08.3.4, positive complete physical numerator | `4/100` | Open | No paired upper-side sign on the same actual family. |
| B08.3.5, admissible masses or sufficient controlled residuals | `8/100` | Open | No actual sequence or effective selection with the original regularity and `N`-scaled residual quantifiers. |
| B08.3.6, shared complete-current supplier | `2/100` | Complete | Its normalization and positive-cut moments are inputs, already credited once. |

The missing increment is not created by subdividing identities or
normalization factors. The existing complete leaf weights and all
acceptance statements remain unchanged. Even a future native-remainder
estimate must be used to satisfy a complete existing acceptance clause
before a scored leaf can be reported.

## 3. Native ordered remainder: exact representation accepted

I compared `haar/native_ordered_kernel_pairing.md` with the original
`complete_ordered_remainder_bounds.md`, equations (9)--(11), and
`exact_kinetic_placement.md`, equations (3)--(14). The common polar
factor composition maps the entire mark, including both transfer
half-powers. It does not identify a separately conjugated bare Haar
generator with the original derivative.

The one-bond central convolution satisfies exactly

\[
\left(K[\partial_\beta^{(e)}\log K
 -(\partial_\beta\log\lambda_0)I]\right)(U,W)
=\left[\frac12\operatorname{tr}(U_e^{-1}W_e)
 -\frac{I_2(\beta)}{I_1(\beta)}\right]K(U,W).
\]

The Bessel derivative identity gives the displayed centering, with no
additional inverse-beta shift. Its two ordered source placements have
the full kernel product-rule identity in equation (5). In the second
placement the full differentiated source product is integrated by
parts. Its density derivative is included in that total derivative,
not asserted to vanish. The two-sided Haar term requires one such
integration by parts and retains the original order of its two color
derivatives.

I independently checked all derivative signs. The outgoing two-step
product is `V_e W_e^(-1)` times `W_e U_e^(-1)`; the incoming one is
`U_b^(-1)W_b` times `W_b^(-1)V_b`. Their Pauli product identities have
opposite epsilon signs, exactly as in the native remainder. The
resulting coefficient is the one printed in equation (8): one half
of the two-step temporal curvature minus `I_2/I_1` times the neighboring
one-step curvatures, with both bond orientations present. The original
complete source remains between `K(U,W)` and `K(W,V)`.

The electric-current coefficient is minus one half of the adjacent
curvature sum; the leading-mark coefficient is minus one half of the
two-step curvature. Consequently the new kernel reproduces the exact
absorbed electric identity and its original scalar `I_2/I_1`.

Pairing this entire mark with the complete current between precisely
`T^((t-2)/2)` and `T^((N-t-2)/2)` is an equality at the actual
denominator `N^3 Z_N c_2(t)`. The source is contracted before the
physical trace, and no charged generator is moved cyclically through
that trace. Both unequal arcs, all four spinor outputs, both coherent
orders and electric/magnetic interference remain.

**This is an exact representation, not a relative estimate.** Positivity
of the two scalar Wilson kernels does not make the intervening odd
source and complete current into a positive conditional gauge measure.
The inherited positive-cut moment acts on an already formed complete
current column. Moving the new internal coefficient to that cut would
require a new full-source identity or quantitative comparison, with
its transfer conjugations controlled. Neither bounded scalar traces
nor an absolute source bound supplies that comparison.

## 4. Complete connected Haar calculation accepted

For the original fundamental generator normalization, each distinct
link of a clover word contributes `-3/4` to its Haar Laplacian.
Both link orientations have the same second derivative. The four-link
curvature and each complete current therefore have eigenvalue `-3`.
The two source link supports are disjoint for every stated period,
including odd periods, so the product eigenvalue is exactly `-6`.

The complete action is even in the original Grassmann variables.
Coefficientwise compact Haar integration by parts is valid before
Berezin integration, including at Dirac kernel strata. Twice integrating
by parts gives the complete score-square-minus-Hessian insertion.
Its vacuum expectation is zero, so the displayed normalized connected
pairing has exact value `-6`. Either first differentiated-source
placement gives `-3` separately.

The full action expansion retains the gauge score square, mixed
gauge/fermion score, quartic fermion square and hopping Hessian. With
the current pair it includes the two-, four- and six-gluino coefficients.
The temporal-link restriction gives `-3,-3/2,-3/2,0` on the ordered
`EE,EB,BE,BB` terms. The separate electric and magnetic reflected
adjoints justify its real polarization with the original two arcs;
the mixed pairing is not assigned a sign from current-norm positivity.

The displayed modulus `6/beta^2` is correct for the explicitly rescaled
complete insertion. At `beta=4 log N` it equals
`3/[8(log N)^2]`. The chosen factor `beta^(-2)` does not identify that
insertion with the native remainder. The complete-action insertion contains
fermion and Hessian terms absent from the isolated one-bond kinetic
score, and the new kernel formula does not remove that distinction.

The beta bridge has the correct sign: the connected gauge-Hessian term
is `-3 beta partial_beta log c_2(t)`, leaving equation (22) of the Haar
proof. No individual term of that signed identity is separately bounded
or assigned a sign by it.

## 5. Signed coupling-average estimate accepted

I independently checked the imported complete-current norm bounds,
negative transfer moment, and the original exponent `N-4`. The physical
constant-gauge canonical-vacuum vector used for the partition lower
bound is invariant and normalized. Scalar Jensen is applied to its full
positive spectral measure; the transfer and trace retain every state.
The positive subset of the spatial gauge integral is used only for this
lower bound, not to restrict the physical integration.

The Haar-ball estimate, complete Fock trace dimension and original
canonical density bounds give the partition constants `93/2` and
`69/2`. Combining them with the same complete current gives exactly

\[
e^{-2^{43}N^4[1+\log(1+\beta)]}
\le c_2(N/3)
\le e^{2^7N^4[1+\log(1+\beta)]}.
\]

In particular the upper coefficient calculation is
`93/2+36+(1096+42)/N<=1027/9<128` for `N>=36`.
The lower calculation uses
`2^31+359/2+2^43(N-4)<=2^43 N`.
All normalization powers in these two comparisons agree with the
unpadded original two-step mark and both original arcs.

The signed connected Wilson-action insertion is exactly
`-partial_beta log c_2(t)` at fixed mass and period. Its integral is
the difference of endpoint logarithms. The proof therefore gives its
stated normalized signed average on both `[beta,2 beta]` and
`[beta,beta+sqrt(beta)]`, with coefficient `2^43+2^7`.
The absolute value remains outside the coupling integral.

The shorter interval has relative width `1/[2 sqrt(log N)]` at the
requested lower endpoint, and its stated upper bound tends to zero.
This does not bound the integrand at that endpoint or its absolute
integral. The common beta response retains the other bonds, magnetic
current, potential, source boundaries, two arcs and partition response.
No equality with the isolated native remainder is proved.

## 6. Actual signed-functional obstruction accepted

The separate [entropy review](entropy_nonauthor_review.md) records my
complete nonauthor audit. It accepts the original Majorana reality and
Pfaffian orientation, all four clover leaves, the full four-momentum
inverse gap, both antiperiodic images, and the unrestricted full-link
neighborhood argument at mass zero.

The inverse error `18/575` yields the full-spinor readout error
`72/575`. Perturbing every link retains every electric and magnetic
term. The complete row and inverse bounds give error `19/64` times
the squared original curvature coefficient, leaving the strict margin

\[
\frac{1078}{575}-\frac{19}{64}
=\frac{58067}{36800}>\frac32.
\]

Thus the raw complete current coefficient has both signs on full
Haar-open sets where the original oriented Pfaffian is positive. Its
smooth nonnegative gauge multiplier in the proof gives a strictly
negative connected variance after normalizing by the actual complete
integrated current. This excludes treating that current-inserted gauge
functional as a positive probability law. It does not exclude a direct
signed estimate for the particular Wilson score or native remainder,
and it does not contradict the positive reflected current norm.

## 7. Exact replay and its limits

I executed the three original checker bodies for Haar, thermal and
entropy with `python -` and `runpy.run_path(..., run_name='__main__')`.
`pathlib.Path.write_text` was intercepted solely to assert that each
generated receipt exactly equaled the existing bytes and suppress the
write. All comparisons and calculations passed with exit code zero.
For the added native-kernel checker I used `python -I -B -` and
`runpy.run_path`, invoking its three check functions directly, without
writing a receipt. Its final script hash matches that of the executed
file.

| Checker | Independently replayed primary groups |
|---|---:|
| `haar/verify_complete_connected_haar_pairing.py` | 4 |
| `thermal/verify_signed_connected_beta_average.py` | 3 |
| `entropy/verify_actual_signed_current_functional.py` | 4 |
| `haar/verify_native_ordered_kernel_pairing.py` | 3 |
| **Total distinct primary groups** | **14** |

The native replay includes the full differentiated density in both
coherent orders, both noncommuting SU(2) product orders and every color,
the scalar centering and original thermal powers. The entropy replay
includes exact left and right temporal inverses at periods 36 and 39,
with all spinor/color indices, and the full-momentum gap polynomial.
The other replays check their stated Casimirs, clover supports,
interference coefficients and exact normalization inequalities.

Replaying these fourteen author groups adds zero new groups. The
arbitrary-period proofs and their analytic scope were reviewed as
mathematics, separately from the finite calculations. No full interacting
compact gauge integral, physical mode truncation or formal proof kernel
was executed by this reviewer. This review reports no hosted validation
result and imports none from a previous packet.

## 8. Frozen scientific objects and handoff

The following SHA-256 hashes bind the scientific content and README
reviewed here. Execution-only manifests, publication receipts and a
future CI run are outside this analytic freeze and cannot enlarge it.

| Reviewed file, relative to this packet | SHA-256 |
|---|---|
| `README.md` | `12c7b026851578b805516e68929f2742e392f080816ebdcd4eadbecd1b72babb` |
| `haar/native_ordered_kernel_pairing.md` | `029cd2c0d6b92a09a9e94df3f680bc0b4776e51885f19d13edbc3b4fb9ff6e78` |
| `haar/complete_connected_haar_pairing.md` | `a759372945699963a7a59e99dcaabd4777a989a4d517bf0b274841e09b7594d9` |
| `thermal/signed_connected_beta_average.md` | `7471ba9dafe9c72062afea72ea4413e5a997a6ba87996f898d8fba190217ccf3` |
| `entropy/actual_signed_current_functional.md` | `979da21a54b5d880ae4c20097040cb2f0849e96d52b4b0c6f0d065e75ff40a5d` |
| `haar/verify_native_ordered_kernel_pairing.py` | `e829c2aa608c21990cd639714c1b5b965585c1f09d4602c763b4e793caf7a6be` |
| `haar/verify_complete_connected_haar_pairing.py` | `ba8121872949711a39dcdbe8831fbb1f3f3ec1ccc80b69b9e2310f7283122a31` |
| `thermal/verify_signed_connected_beta_average.py` | `bc3ac56272e7bb8e71a66b5e3f581f8cf1b763badde1a5ddb2581c926a99278f` |
| `entropy/verify_actual_signed_current_functional.py` | `9d6d499aef21b3aa8be0f3f7b4c3a1a105d41c2283022d03d7b1eb8f4288d90b` |

I also read the final component reviews. Their decisions agree with
the independent analytic audit above; none assesses its author's own
scientific proof. Their frozen hashes are:

| Component review | Reviewer | SHA-256 |
|---|---|---|
| `thermal/review_native_ordered_kernel_pairing.md` | `/root/connected_thermal` | `d879de1555914c64ad573aea7180acf3c197d6ddef2b43084415c938182e68dc` |
| `thermal/review_complete_connected_haar_pairing.md` | `/root/connected_thermal` | `42da732f7dbed21d0833f6749091d00367c3558a902219f844df15c3d3f4a376` |
| `haar/review_signed_connected_beta_average.md` | `/root/connected_haar` | `3ca5dabab385ce04776a924884331660bdf089e06bb83b971c6106a56d7cd6e6` |
| `reviews/entropy_nonauthor_review.md` | `/root/connected_acceptance` | `7b3d14dacb7de970ebb2a82c4f179bd00d14c06cac5b8ee507e15902ed89b47a` |

The next missing mathematical comparison is the complete native kernel
inside the original signed thermal pairing, with its full intermediate
source, relative to the original integrated current at the prescribed
coupling. The exact Haar identity, the signed beta average and the
nonpositivity obstruction do not jointly supply that comparison.
The still-open numerator signs and regular mass residual remain under
their complete original acceptance clauses. The ledger and both
assessments receive no edit from this review.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/connected_acceptance`.
