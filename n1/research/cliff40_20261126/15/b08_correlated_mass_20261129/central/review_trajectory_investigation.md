# Independent review of the fixed-trajectory investigation

29 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/correlated_central_32`.
This is a distinct internal AI analytic and scope review, not external
human refereeing or formal proof verification.

## 1. Frozen record and source inspection

Reviewed file: `trajectory/fixed_trajectory_investigation.md`.
Final size: **8114 bytes**. SHA256:
`8dcb92df2f9fd76d1cd0813c10d2a51050286188d9732c3d1f3c9cf31e283809`.
Input: PR 211, `0248e80c6d1801fc7475feca660fc1f6e5cea209`.

I read the complete record and checked its imports against the exact
input sources. The massive-reference endpoint theorem, fixed-coupling
strategy audit, complete same-law mass recentering, first-step Ward
remainder theorem and original common-zero theorem were independently
fetched at this commit. Their Git blobs agree with the record. The
complete all-period reference determinant file was read from its
byte-identical input copy; its Git blob was independently recomputed as
`c239929abce5b30522320ee2889c30b3a3b1fab8` and matched to the input tree.
The full integrated mass response was also fetched independently and
matched to `8332761b54d4d15f704bfa08fb904b2a934a8242`.

## 2. Mathematical and physical scope checks

The regular-prefix statement is valid: a nonzero one-variable mass
polynomial has only finitely many zeros, so every positive-length cap
interval contains a regular mass. A finite prefix does not affect an
already proved limiting residual tail. This gives no residual bound
on the remaining infinite sequence.

The two reference endpoint fractions are exactly the values of
`m(2+m)/(2(1+m))` at the two admitted endpoints:

\[
\frac{(1/2592)(2+1/2592)}{2(1+1/2592)}
=\frac{5185}{13442112},\qquad
\frac{(-1/2592)(2-1/2592)}{2(1-1/2592)}
=-\frac{5183}{13431744}.
\]

The source proves a finite strictly positive limit after multiplying
the determinant by `(1+m)^2 N^8 exp[(2N/3)|log(1+m)|]`, for each fixed
nonzero mass in the cap. The revised record states precisely this
rescaled limit. It does not assert a finite-period factorization or
uniformity through zero mass. The separate all-period source supports
the reference determinant's strict positivity on the whole cap.

The half-loss coefficient is exactly

\[
90\cdot146279772979200=13165179568128000.
\]

For `N>=2^16`, the imported inequality `log N<=N^(1/4)` indeed gives
`N/(log N)^2>=sqrt N`, so the prescribed squared coupling eventually
exceeds the stated comparison-loss scale, subject to the original
supplier's sufficiently-large-period conditions. Its correct meaning
is a failure of a uniform small-loss comparison throughout the
unrecentered coupling interval from zero to the prescribed coupling.
It does not determine a numerator, determinant, or residual at that
coupling itself; a comparison could recover after an earlier loss.
The record makes no such pointwise sign or nonexistence claim.

The bound `Re D'(m)>=3m/(1+m) I` is the genuine all-compact bare-block
bound on `|m|<=1/108`. The complete normalized-kernel identity preserves
the fine Pfaffian, sources and contacts. Its extracted scalar coordinate
is not identified with the original separated Ward mass.

The first-step Ward-remainder theorem does have the displayed
`exp(-bL/4)` factor. It applies to six local first-momentum readouts of
the complete extracted remainder, on its own admitted first-step
domain. The revised record explicitly retains `g<=1/4`, `L>=9`,
`4b<=sigma/2` and the other source/analytic-radius assumptions. These
local readouts are not the integrated ratio at separation `N/3`, and
the source supplies no iteration theorem for all later steps.

Finally, the displayed two-by-two current map has determinant equal
to the strictly positive original Wronskian. It correctly characterizes
common zeros without orienting the physical electric-readout pair.
The raw mass insertion and the normalized vacuum term have the correct
signs. Both independent histories, the complete Pfaffian score,
propagator response and continuation through kernel strata remain.

## 3. Corrections and disposition

Review requested clearer distinction between the scaled reference limit
and finite-period factorization, an explicit all-period source pin,
the first-step-domain assumptions, and the fact that mere absolute
convergence does not imply relative control. Those wording and scope
corrections are present in the frozen version.

I accept the record as an accurately scoped account of an unsuccessful
trajectory attempt. Its statements are inherited consequences; no new
physical central value, small residual, endpoint bracket, or tuned
family was established. The arithmetic and source-identity checks in
this review add **zero scientific groups** and evaluate **zero physical
integrals**. New completion credit is **0**; reviewed score remains
**40.44**, and this record does not establish **40.47**.
