# Erratum: the original electric highest mass coefficient is negative

Human operator: Li Botao. Author/reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/admissibility_scope_4045`. Original Wilson–Majorana B08.3,
Issue 149, PR 166. Internal AI review; no external human refereeing
or formal verification.

Input commit: `f3692cd2fc578b86139bd51bf7a3cdeee04b4c5c`.
Input tree: `7d5642d4f53426088881047563419bd075415484`.
No original source or previous packet was edited by this note.

## 1. Exact correction

The first displayed formula in section 2 of
`n1/research/cliff40_20261126/15/b08_actual_signal_20261128/genericity/actual_resultant_route_audit.md`
incorrectly states

\[
[m^{6N^4-N/3}]\widehat\tau_1=E(N/3-1)>0.
\]

Its cited calibration instead proves

\[
\boxed{
[m^{6N^4-N/3}]\widehat\tau_1=E(N/3-1)<0,
\qquad
[m^{6N^4-N/3}]\widehat\tau_2=-E(N/3-1)>0.}
\]

Here the square brackets and `E` retain their original coefficient
and complete pure-gauge integral meanings. No sign convention is changed.
The domain used for this quantitative conclusion is the original
`3|N`, `N>=36`, `t=N/3`, `beta>=4`.

## 2. Independent verification from the original complete transfer formula

The source is
`b08_numerator_conditioning/mass/sources/absolute_original_determinant_anchor.md`
beneath `n1/research/cliff40_20261126/15/`. Its equation (10) defines
`E(u)` by the full electric clovers and their original adjoint temporal
line. Equation (19) retains both electric half-clovers and gives the
skew-adjoint Haar derivative mark. Reversing that electric mark therefore
gives minus its adjoint. Equation (20) is exactly

\[
-E(u)=\sum_i\operatorname{Tr}_0
\left(T_0^{N-u-2}J_{0i}^{\dagger}
T_{\mathrm{adj}}^{u-2}J_{0i}\right).
\]

Every transfer eigenvalue in these complete trace spaces is positive.
The electric mark is nonzero: the source's equations (27)–(29) prove

\[
\|J_{01}\|_{\mathrm{HS}}^2
\ge\frac{3}{169\beta^2}e^{-36\beta N^3}>0.
\]

Thus the trace is strictly positive, so `E(u)<0`. The complete inverse
moment and power argument in the same proof gives, for `2<=u<=N/2`,

\[
-E(u)\ge
\frac{[3e^{-36\beta N^3}/(169\beta^2)]^{N-u-1}}
     {36^{N-u-2}}>0.
\]

The leading two-current coefficients are equations (12) of that source
and (12) of the cited
`b08_actual_tuning_20261128/tuning/sources/full_ward_numerator_calibration.md`.
They include the original `-1/2` coefficient of the earlier centered
time slice and read

\[
[m^{6N^4-t}]\widehat\tau_1=E(t-1),
\qquad
[m^{6N^4-t}]\widehat\tau_2=-E(t-1).
\]

At `u=t-1=N/3-1`, the explicit inequality is

\[
-[m^{6N^4-N/3}]\widehat\tau_1
=[m^{6N^4-N/3}]\widehat\tau_2
\ge
\frac{[3e^{-36\beta N^3}/(169\beta^2)]^{2N/3}}
     {36^{2N/3-1}}>0.
\]

No finite-mass integrand sign, common-current sign, or sign of the
physical numerator on its original small mass cap follows from this
highest coefficient.

## 3. Dependency and scientific-scope impact

The original source and calibration are mutually consistent. Their
positive determinant and Ward-numerator leading coefficients remain

\[
[m^{12N^4-2t-1}]\widehat\delta=-4B(t)E(t-1)>0,
\]

\[
[m^{12N^4-2t}]P=-2B(t-1)E(t-1)>0,
\]

and the exact quotient-response leading coefficient remains

\[
8B(t-1)B(t)E(t-1)^2>0.
\]

These signs use `B(u)>0` and `E(u)<0`; they require no correction.
The error is in the later genericity note's transcription of the
individual `tau_1` coefficient, not in the full spinor contraction,
centered-difference sign, transfer reflection sign, original Ward
identity or quantitative calibration.

The genericity argument uses only that both leading coefficients are
nonzero. Consequently its conclusions survive the correction:

- Both full mass polynomials are nonzero at admitted positive coupling.
- This does not prove a nonzero resultant, a common-factor exclusion,
  a discrete bad-coupling set, or a single admissible running constant.
- The center-symmetry proof of the beta-squared factor is independent
  of the electric leading-coefficient sign.
- Fixed-period large-beta real-cap regularity remains an inherited
  ordered-limit result, with no new simultaneous-cutoff conclusion.

The adjacent distinct review says only that the leading coefficients
are opposite nonzero multiples, and the integration review and README
use only nonvanishing. Those statements require no sign reversal.
Their immutable reviewed-byte receipts must remain historical: the
corrected note is a new byte version and must not be represented as
having the old digest. A new correction/review receipt can bind the
new bytes after a distinct review.

No completed criterion is invalidated by this transcription correction.
No uncredited criterion is completed. The score remains exactly
`2021/50=40.42` and all original sign/admissibility obligations remain.

## 4. Propagation search and its scope

The adjacent source receipt records the full input-tree blob IDs and
local SHA-256 values of every quoted source and the dependent review
files, plus the source bytes' agreement with the immutable input tree.

The available partial mirror was searched across all local `n1`
Markdown, Python and JSON files for explicit positive-`E` assertions,
and all files beneath the actual-signal packet were inspected for uses
of the leading electric coefficient. The only bare `E(... )>0`
assertion found is the erroneous formula above. The other positive
matches are the correct products `-2B E>0` and `8B B E^2>0`.
The complete input tree was additionally checked for byte-identical
copies of the erroneous blob. This is a complete duplicate-blob search,
not a claim that every textual blob absent from the partial mirror was
searched by contents. The receipt explicitly records that boundary.

The root coordinator is responsible for any narrowly scoped historical
packet correction and its distinct review. This author has not edited
the historical packet, its manifests or any canonical assessment.
