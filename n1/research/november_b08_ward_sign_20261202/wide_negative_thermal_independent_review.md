# Independent analytic and scope review of the negative thermal comparison

1 December 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, `/root/score_audit`, distinct
from the negative-endpoint research author. This is an internal AI review,
not external human refereeing or formal proof-kernel verification.

## Decision

Accept the complete free Wilson–Maxwell comparison at bare mass `-1/2`,
with the final artifact hashes bound in the accompanying receipt. Its
analytic proof and exact finite prefix establish a strictly negative
complete comparator numerator at every `3 | N`, `N >= 36`, and the stated
cutoff-independent lower bound for the smaller singular value of its
normalized two-row derivative matrix.

This accepts **zero new construction points**. The comparator is not the
original compact Wilson–Majorana signed gauge integral. The final comparison
inequality is a sufficient hypothesis, not an established interacting
estimate. B08.3.3 and the remaining mass-tuning/trajectory gates remain open.

The final proof SHA-256 is
`d819381dca302850cd6ef1d2f97dd27f31a671e8be3d3b2819e91fe7ff8a6fe6`;
the independently executed verifier SHA-256 is
`aa7d0f68856d91d7c51407b716727946ce3e4b900ff75499b359ed4612376f25`.
I inspected the final Section 6 interval amendment after the unchanged
verifier replay. The amendment relies on the inherited analytic theorems
checked below and does not require a second finite-prefix replay.

## Source and normalization checks

I independently fetched the three primary source files at immutable commit
`8acf787e26b8e7dd12e973d5f33c1361e8da886e`:

| File under `n1/research/openai_november_reproduction_20261201/majorana_elimination/` | Returned Git blob |
|---|---|
| `finite_thermal_critical_mass.md` | `6f45b6c39dcb2e616b22adc95f71179c2846164f` |
| `finite_thermal_negative_ward.md` | `e86c93c640034b90700def4484004baaae9921f4` |
| `check_finite_thermal_negative_ward.py` | `04096aef5d5d6b30f118bc0bd90aebef5c900f00` |

The fetched mathematical text agrees with the local reference copies. Each
local copy has one additional final newline compared with the connector's
returned content; I do not claim byte equality between those representations.
The new proof extends the exact residue formulas to `m=-1/2` by checking
`A >= 1/2`, the Wilson energy lower bound `E_f >= log 2`, and all displayed
pole denominators. It does not extend a small-cap asymptotic estimate by
assertion.

The six complete comparator rows retain the full spatial mode sum, all four
fermion/photon orientation pairs, the original four-leaf clovers, the exact
centered time difference, and the finite-volume electric zero-spatial term.
The latter has precisely the two coefficients

\[
 \frac{6\,2^{-t}}{N^4(1+2^{-N})},\qquad
 \frac{6\,2^{-(N-t)}}{N^4(1+2^{-N})}.
\]

Their derivative multipliers are `-3/4` and `+3/4`. The separated times
`t,t-1,t+1` are disjoint modulo `N` from the electric contact support
`{0,1,-1}`. The comparator's existing omitted constant Maxwell-potential
mode remains part of its definition. This is not a claim to integrate the
original compact holonomy sectors.

The numerical raw-numerator margin is explicitly in the pinned comparator
units, with its common positive color/spin and divided-clover normalization
removed. The normalized matrix entries and its singular-value margin are
unchanged by that common factor. In the conditional comparison to the
original physical law, the full signed partition and both independent
integrations are restored in the displayed identity for the actual raw
numerator. No free amplitude is substituted for an actual-current amplitude.

## Independent analytic checks

I independently expanded the four orientation terms. Their exact folding
gives the stated `u_e`, `v_e`, and `u_o`, all strictly positive. The even
function `sinh(z) sinh(h z)` is increasing on positive `z`, and the odd
function `sinh(z) cosh(h z)` is increasing on the entire real axis. This
checks the signs even when `E_f - omega` is negative. The source dictionary
then gives exactly

\[
 \partial Q_\sigma=-A_E+\sigma L_E,\qquad
 \partial p_\sigma=-(A_E+A_B)+\sigma(L_E-L_B),
\]
\[
 P=4(A_B L_E+A_E L_B).
\]

Every product is between complete already summed rows, not between
same-mode integrands. The electric zero-spatial contribution has the signs
and factors `1/2` stated in the definitions of `A_E` and `L_E`.

For the six axial modes and `N >= 96`, I checked the bounds on `w`, `x`,
`a(k)`, the two clover coefficients, and the damping exponent. In particular

\[
 2A(\cosh E_f-5/4)=w/2+w^2-\sum_i y_i^2
\]

lies between zero and `w A`, proving the energy estimates used in the
uniform proof. The six contributions bound each `L` above by
`-(9/35) N^-4 2^-t`, and each `A` below by
`(27/140) N^-4 2^-t`. The positive-sign remainder is confined to `x>0`,
where `w>3/4` and `omega>1`; retaining all such modes gives exactly
the upper bound `24192 2^-t exp(-N/3)`.

I checked the exact comparison at `N=96` and the monotonicity of
`N^4 exp(-N/3)` thereafter. Thus the remainder is at most
`(1/20) N^-4 2^-t`, leaving `L_E,L_B <= -(1/5) N^-4 2^-t`.
Substitution into the complete determinant gives

\[
 P\le -\frac4{25}N^{-8}2^{-2N/3}.
\]

During review I requested an explicit justification for discarding other
modes when lower-bounding the full positive norms. The final proof supplies
the exact weighted-variance identity

\[
 E\sum_i q_i^2c_i-B\sinh^2\omega
 =(1+w/2)\sum_{i<j}q_i^2q_j^2(c_i-c_j)^2\ge0.
\]

Together with the source pole identity, it gives
`C^2 <= E B (1-x^2)` and hence nonnegativity of the complete full-current
weight for each orientation and temporal spin. I checked that identity
directly. This is essential for the lower bound for each `p_sigma`;
an unqualified omission of signed contributions would not suffice.

I also checked the full spatial shell bound. The counting factor is at most
`26 q^2`, the radial norm is less than `2 q`, and the geometric shell sum is
exactly `705/8`. These yield the stated upper bounds `6000000` on each norm
and `340000000` on each absolute derivative, in units `N^-4 2^-t`.
The determinant/Frobenius bound and positive row rescaling therefore give

\[
 \sigma_{\min}\ge
 \frac{2/25}{680000000\cdot6000000}
 >\frac1{60000000000000000}.
\]

## Exact finite prefix and implementation audit

I independently ran

```sh
python -I -B verify_wide_negative_thermal.py
```

on the candidate verifier. It exited successfully after all twenty
periods `36,39,...,93` and its analytic-constant checks. For every finite
period it certifies

\[
 P/(2p_+p_-)<-1/2,\qquad
 \widehat\delta/(2p_+p_-)>3/4,\qquad
 \|\text{normalized matrix}\|_F^2<9.
\]

Both row norms are certified strictly positive. The determinant identity
then gives a smaller singular value strictly greater than `1/6`.

I inspected the interval implementation. Addition and multiplication round
outwards on a common dyadic grid; reciprocals reject intervals meeting
zero; integer square roots provide outward root bounds. The Machin
arctangent intervals and the alternating sine series have the correct
remainder signs. All thermal exponentials are evaluated as integer powers
of the exact algebraic pole expressions. No floating-point evaluator is
used. The permutation and sign multiplicities include every spatial mode,
with a single Nyquist sign at even period. The `k=0` formula is handled
separately and retains both thermal images.

For example, the independently reproduced numerator enclosures are

\[
 \frac{-945734141664}{10^{12}}
 \le \frac{P_{36}}{2p_+p_-}
 \le \frac{-945734141663}{10^{12}},
\]
\[
 \frac{-701838609317}{10^{12}}
 \le \frac{P_{93}}{2p_+p_-}
 \le \frac{-701838609316}{10^{12}}.
\]

These finite calculations certify the finite prefix only. The infinite
tail is supplied by the analytic argument above, not by extrapolation of
the computed periods.

## Exact boundary of acceptance

If the actual signed-theory normalized matrix differs from the comparator
by less than the displayed singular-value lower bound in operator norm,
and both actual reflected norms are positive, the straight segment of
real matrices remains invertible. Its determinant keeps the negative
sign. This conditional implication is correct.

The required actual matrix estimate has not been proved. The result does
not establish an actual numerator sign, same-mass determinant exclusion,
critical root, small physical residual, or interacting trajectory. The
full compact measure, all holonomies, Majorana interactions, and original
current contacts must enter any future proof of that estimate. The
comparator theorem does not estimate their difference by itself.

The fixed mass `-1/2` has a verified common auxiliary parameter interval
with the inherited positive upper side, as checked below. Its actual
negative numerator remains unproved. The literal sign criterion permits
such auxiliary sides; the original critical/residual cap remains
unchanged and is not satisfied merely by this mass choice. Consequently
the present theorem does not complete B08.3.3 and the reviewed
construction score remains `1012/25 = 40.48`.

## Actual common auxiliary interval

At the coordinator's request I separately checked that finite-cutoff
interval availability is an established input, not an additional unknown
in the conditional comparison. I fetched these immutable files at
`9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`:

| Path under `n1/research/cliff40_20261126/15/` | Returned Git blob |
|---|---|
| `b08_bv_current_defect_20261201/mass/complete_heavy_mass_polynomial_margin.md` | `0178745115361ae7ba320b086b4eeb1d8d71af35` |
| `b08_tuning_existence_20261128/normalization/explicit_signed_partition_floor.md` | `d69be5f68cfd7e2d4b1cea9757565efb5be63d92` |
| `b08_tuning_existence_20261128/inputs/wilson_mass_normalization.md` | `4ee9b8002ebc3b729d54cf3f2a25879079a0f901` |
| `b08_bv_current_defect_20261201/reviews/acceptance_scope_and_mass_domain_audit.md` | `0219964d4bd2e6d3b3cd7f08fc4e4d1e06a0876b` |

The same family uses every integer `N >= 36` divisible by three,
`t=N/3`, `g_N^2=1/log N`, `beta_N=4 log N`, and the inherited endpoint

\[
m_N^+=1+2\,24^{12N^4}N^{192N^4}(416N)^{4N/3}.
\]

Every mass in `[-1/2,m_N^+]` lies above minus one. Equations (1)--(2)
of the signed partition floor therefore prove for the original law

\[
Z_N(m,4\log N)
\ge\left[\frac{2^{-6}}{576^4e^3(4\log N)^6}\right]^{N^4}
>\left[\frac1{2^{63}N^6}\right]^{N^4}>0.
\]

The strict rational comparison uses `576<2^10`, `e^3<2^5`, and
`4 log N<4N`; no unknown compact minimum is introduced. The primary
thermal transfer identity at
`dca73e7869c364b5a1a712f1da1ce65a6974ef6a`,
`n1/research/stage25_20261124/source_transfer_theorem.md`,
equations (20)--(24), holds for every positive temporal integer. It keeps
the gauge holonomies and the antiperiodic Majorana seam. Thus this
interval verification covers both parities of the required periods.

The original complete source coefficients are finite mass polynomials;
the positive denominator makes their normalized coefficients real
analytic throughout this real interval. The original numerator product
is therefore continuous there, without assuming a nonzero determinant
in the interior. The inherited upper numerator and determinant margins
in equations (4), (15), and (19) of the upper-endpoint theorem do not
depend on the choice of lower side. They remain valid at the same
`m_N^+` on this candidate paired interval, with no second award.

Finite complete-source and response bounds can also be made explicit.
Use the notation `V=N^4`, `2k` ordered mass-independent source rows
`F_j`, and bounded mass-independent gauge spectator `O` from equations
(7)--(11) of the mass-normalization source. For every `m >= -1/2`,

\[
\left|\left\langle O\prod_{j=1}^{2k}(F_j\lambda)\right\rangle_m\right|
\le 2^k15^{6V-k}
\sup_U\left[|O(U)|\prod_{j=1}^{2k}\|F_j(U)\|_2\right].
\]

Indeed `(m+8)^(6V-k)/(1+m)^(6V)` decreases with `m>-1`, so its
maximum on this domain is its displayed value at `m=-1/2`. A complex
Cauchy circle of radius `1/2` around the real mass gives
`||D_W(z)|| <= m+17/2`. The corresponding ratio is bounded by
`2^k16^(6V-k)`. Combining the resulting raw polynomial derivative
bound with `0 <= partial_m log Z_m <= 6V/(1+m) <= 12V` gives

\[
\left|\partial_m\left\langle O\prod_{j=1}^{2k}(F_j\lambda)\right\rangle_m\right|
\le 2^k\left[2\,16^{6V-k}+12V\,15^{6V-k}\right]
\sup_U\left[|O(U)|\prod_{j=1}^{2k}\|F_j(U)\|_2\right].
\]

These are finite-cutoff bounds for every even source degree through
full saturation; odd total degree vanishes. Finite sums retain every
composite coefficient and contact. Their volume growth supplies no
new uniform C14 estimate, critical locality, or actual negative sign.
They are attributed corollaries of the existing normalization and
complete-minor theorem, not new construction credit.

The unchanged B08.3.3 acceptance requires a common verified parameter
interval and the same coupling data. The accepted mass-domain audit
explicitly distinguishes that finite auxiliary requirement from the
cap-only critical and residual obligations. An enlarged candidate
common declaration must be kept consistent for both sides; it does
not retrospectively alter the old manifest. The actual interacting
comparison and the original cap witness remain open.
