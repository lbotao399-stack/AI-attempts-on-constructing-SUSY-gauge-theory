# Distinct analytic review: complete connected Haar pairing

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/connected_thermal`.
Authors reviewed: `/root` and `/root/connected_haar`.
Task `cliff40-15`, Issue 149. Scientific input:
`2ba2f6970e4f4ab87f25911f5f1dcb94287b9151`.

This is an internal AI review by a nonauthor of the Haar calculation.
I did not derive its claims for the authors. I requested a precise
prior-source citation for the separate electric and magnetic
reflected adjoints; the authors added it without changing the
result. I also reviewed their subsequently added first-order
placements, equation (11a). This review does **not** assess my own
`signed_connected_beta_average.md` theorem.

## Frozen objects and verdict

| Object | SHA256 |
|---|---|
| `haar/complete_connected_haar_pairing.md` | `a759372945699963a7a59e99dcaabd4777a989a4d517bf0b274841e09b7594d9` |
| `haar/verify_complete_connected_haar_pairing.py` | `ba8121872949711a39dcdbe8831fbb1f3f3ec1ccc80b69b9e2310f7283122a31` |

**Accepted at the stated scope:** the full four-dimensional
score-square-minus-Hessian connected pairing has actual-current
ratio exactly `-6`; either first-order differentiated-current
placement has ratio `-3`; and the temporal-link restriction has
the stated full electric/current polarization with both original
thermal arcs. The original signed Grassmann measure, all fermion
score terms and both interference orders remain.

**Not accepted as a consequence:** an estimate for the native
ordered electric remainder, a pointwise smallness statement for
the full beta response, physical numerator orientation, admissible
tuned masses, or new scientific credit. No original scored leaf
is completed by these identities alone.

## 1. Original normalization and the two Casimirs

I compared the action and source definitions with
`b08_ordered_current_20261129/physical/inputs/current_and_ward.md`,
especially its equations (1)--(5). Its gauge action is
`S_W=2 sum_p(2-tr U_p)` and `beta=4/g^2`, hence the coefficient
in the reviewed action is exactly
`beta sum_p(1-tr U_p/2)`. The Majorana action is exactly
`lambda^T C D_W lambda/2`, with its original oriented measure.

For `T_j=-i sigma_j/2`, the fundamental Casimir is `-3/4`
and the adjoint Casimir is `-2`. An inverse link differentiates
as `-U_e^(-1)T_j`; its second derivative has the two minus
signs canceled and inserts `T_j^2` on the right. Thus both
link orientations contribute the same fundamental eigenvalue.

Every clover word and its inverse have four distinct links for
the original periods. The original curvature is the linear
combination `sum_p(U_p-U_p^(-1))/8`, with no constant term.
Its full Haar eigenvalue is therefore exactly

\[
4\left(-\frac34\right)=-3.
\]

The gamma matrices and site gluino variables are fixed under these
link derivatives. This proves the same eigenvalue for each
complete original spinor source. No color, spinor, clover leaf
or occupation is discarded.

## 2. Separated supports, including odd periods

The actual link times of a clover based at time zero belong to
`{-1,0,1}` modulo N. At time `t=N/3` they belong to
`{t-1,t,t+1}`. Since `t>=12` and `N-t>=24`, these bands
are disjoint. This reasoning does not depend on parity or on
the spatial position of the timeslice-summed current.

Consequently the mixed product-rule term vanishes link by link,
and the product eigenvalue is exactly `-3-3=-6`. The finite
verifier's periods `36,39,42` include the first odd original
period; those fixtures support the calculation but are not its
arbitrary-period proof. The disjoint-band argument supplies that
proof for every original `3|N`, `N>=36`.

The electric and magnetic products are never split for purposes
of estimating their magnitudes. All four ordered products occur
with the global coefficient `-6`.

## 3. Signed integration by parts and connected subtraction

The complete action and its Haar derivatives are even Grassmann
elements. Its exponential is the ordinary gauge weight times a
finite Grassmann polynomial, so coefficientwise compact Haar
integration by parts applies without inverses or regularity
exceptions at Dirac kernel strata.

Two integrations by parts give a positive combined sign. The
derivative identity for the complete weight is exactly

\[
X_{e,j}^2 e^{-S_{\mathrm{total}}}
=\left[(X_{e,j}S_{\mathrm{total}})^2
-X_{e,j}^2 S_{\mathrm{total}}\right]e^{-S_{\mathrm{total}}}.
\]

Moving both derivatives to the complete separated source gives
the `-6` matrix identity. With no current inserted, the same
Haar integral is zero. Thus the vacuum subtraction displayed in
equation (11) is the correct connected subtraction, and the
denominator remains the actual complete `c_2(t)`.

For equation (11a), one integration by parts puts the derivative
on `(X chi_t)chi(0)^T`, or on `chi_t(X chi(0)^T)`.
Disjoint support removes its cross term, while the second
derivative on the same current gives `-3`. Also
`<X_(e,j) S_total>_m=0` separately, so both first-order
placements have their connected values as stated.

No positive gauge law for the source is used. In particular the
square in the insertion is not treated as a nonnegative number
after the signed Grassmann integration. No individual colored
Haar generator is moved cyclically in a physical Hilbert-space
trace; all these operations are on the original full Haar
integral, where the required integration-by-parts identity holds.

## 4. Full gauge and fermion Hessians

The gauge Hessian has the exact sign

\[
\sum_{e,j}X_{e,j}^2
\sum_p(1-\tfrac12\operatorname{tr}U_p)
=3\left[6N^4-\sum_p(1-\tfrac12\operatorname{tr}U_p)\right].
\]

Each complete forward or backward Wilson hop has one adjoint
link. Its Haar second derivative is `-2` times that hop, so
the Wilson coefficient `-1/2` gives

\[
\sum_{e,j}X_{e,j}^2D_W(m)=2[(m+4)I-D_W(m)].
\]

The spin matrices, all four directions, both orientations and
the antiperiodic seam signs remain attached to their full hops.
The last Majorana Hessian consequently has coefficient one
after multiplying by the original `1/2` in the action.

Squaring the full score gives precisely a gauge square, a
mixed term of coefficient `beta`, and a fermion square of
coefficient `1/4`. The even insertion contains Grassmann degrees
zero, two and four; multiplying by the complete two-current
source retains degrees two, four and six. No quartic square,
coincident-source contact or fermion hopping response is omitted.

In the beta-response bridge, connected subtraction removes the
constant plaquette count. The gauge-Hessian contribution is
exactly `-3 beta partial_beta log c_2(t)`, so the sign and
normalization in equation (22) are correct.

## 5. Temporal restriction and both original arcs

Each electric clover has two temporal links, and each magnetic
clover has none. The temporal eigenvalues are exactly `-3/2`
and zero. On the separated product this gives the coefficients

\[
EE:-3,\qquad EB:-\frac32,\qquad BE:-\frac32,\qquad BB:0.
\]

The two mixed source orders remain distinct. The temporal
gauge Hessian is `3 beta/2` times the temporal plaquette trace
sum; its fermion Hessian contains both full temporal Wilson
hops with the displayed original `1/2`.

I checked the separate reflected adjoints in the pinned
`b08_ordered_current_20261129/physical/inputs/physical_current_discrete_wronskian.md`,
section 2, equations (6), (8)--(9). Equation (6) treats electric
and magnetic clovers separately; the full-strip construction
lifts either reflection identity to its complete two-step mark.
Thus real polarization is legitimate for the electric part of
the full current. It gives the factor two in the real
Hilbert--Schmidt pairing, which combines with `-3/2` to give
the exact coefficient `-3` in equation (20).

The left and right factors remain exactly
`T^((t-2)/2)` and `T^((N-t-2)/2)` on both marked columns.
This includes half-integer left powers when N is odd. The
result is a mixed full/electric pairing, not a squared electric
norm, and its sign is not inferred from positivity of `c_2`.

## 6. Native remainder and acceptance scope

The full-action Haar score includes the fermion hopping
derivative and its complete higher-degree sources. It is not
the native one-bond kinetic beta score with a full canonical
source between that score and its Haar generator.

The exact modulus `6/beta^2` is valid for the explicitly
rescaled complete insertion in equation (12). The factor
`beta^(-2)` is stated openly; it does not prove that the
insertion is the native ordered electric remainder. The
manuscript consistently retains this distinction. No local
symbol cancellation or unmarked absolute norm is substituted
for the displayed signed integrated identity.

Likewise, no inference from a signed coupling average to a
pointwise ordered remainder estimate is made here. The source
and arc comparison still missing in the native problem must
be supplied separately. This review supports no numerator
sign, tuned-mass sequence, scoring leaf or ledger change.

## 7. Verification actually performed

I loaded the final author verifier with `runpy.run_path`, under
Python isolated mode, and invoked these four functions:

* `check_casimirs`;
* `check_clover_support`;
* `check_complete_score_algebra`;
* `check_full_interference`.

All returned successfully. The output is bound to the frozen
proof and checker hashes in `haar_review_replay.json`. It
includes 288 complete oriented clover words over the stated
even and odd fixtures, all Casimir signs, both first-derivative
placements and all interference coefficients. Replaying these
author groups adds **zero** new distinct check groups.

The analytic review above supplies the nonauthor reasoning;
the finite checks are not a formal proof kernel, an external
human review or an evaluation of the full interacting integral.
The supported score remains 40.44.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/connected_thermal`.
