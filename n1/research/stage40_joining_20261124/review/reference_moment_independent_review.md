# Independent review of full-reference moments and scalar compensation

**24 November 2026. Human operator:** Li Botao. **AI reviewer:** ChatGPT,
GPT-6 Astra Pro, coordinating agent. The reviewed theorem was authored by
the separate scope-review agent. This is internal AI review.

Input: `3a1ef24ce9aa14136449c3935b159c9be1332f9c` and
[uniform_reference_moments_and_compensation.md](uniform_reference_moments_and_compensation.md).

**Verdict:** accepted for the specified positive repeated reference and
its explicit conditional scalar-compensation application. The actual
later interacting physical family is not shown to satisfy that condition.

## 1. Relative action and every coefficient

I checked the exact square identity against the pinned
`positive_compact_reference.md`, rather than transferring its unshifted
lower bound after an extensive background subtraction.
For the middle square, the background Hermitian norm is at most
`2 delta sqrt(M_K+kappa) S_0`. The trace cross term costs its product
with the complete matrix change. A link has six plaquette occurrences;
a translated path has its full length count. These give exactly

\[
 12\delta(M_K+\kappa)S_0^2
 +24\delta^2(M_K+\kappa)S_0S_1
\]

multiplying the summed link lengths. The nonnegative square of the
change is retained for the upper estimate. Weighted Cauchy–Schwarz gives

\[
 24(M_K+\kappa)S_0(S_0+\delta^2S_2)
\]

multiplying the summed squared link lengths. Arguments of these lattice
sums are the explicit gauge exponent in the authored note.

For the last scalar square, its background deficit is at most
`delta^2/2`; its change is at most one half the four-link length sum.
The lower cross cost is `6(1-kappa) delta^2` per summed link length.
Its positive square contributes at most `12(1-kappa)` per squared
link length. Together with the Wilson contribution `12 kappa` and
the complete normalized-kernel contribution `1/18`, this gives

\[
 12\kappa+12(1-\kappa)+\frac1{18}=\frac{217}{18}.
\]

The original noncommuting filling count and principal chord inequality
then yield the stated constant, with no background-volume loss:

\[
 722\cdot1704=1230288,\qquad
 c_g=\frac{\alpha}{1230288\pi^2}.
\]

All counts are covering-space occurrence counts. They also bound
periodic coincidences without deleting windings.

## 2. Full corrected Pfaffian

I checked the trace-norm bound for a complete twelve-coordinate
spinor-color block. The path derivative costs `12 times 4 = 48` times
the full first displacement sum; one half the inverse bound `4 M_f`
gives the coefficient `96 M_f` in the logarithmic derivative.
For the scalar curvature penalty the factors are

\[
 \frac12\cdot4M_f\cdot12\cdot6\cdot6
       =864M_f.
\]

The multiplier contributes its additional exact
`M_f R^2[72 S_1+288]^2(12R+1)^4`.
Only the corrected reference is inverted. Its full compact gap and
positive oriented Pfaffian are inherited from the independently reviewed
reference theorem. A zero of the uncompensated physical Pfaffian is
not excluded or divided out.

For a complete cell, Young's inequality gives the exact factor

\[
 \frac{244}{2}=122
\]

in the lower bound. The declared coupling restriction makes the
remaining negative term at most one per cell. It does not depend on
volume, reference depth, or a selected exterior field.

## 3. Normalized simultaneous moments

I checked the Haar Gaussian upper integral, its bounded-cube lower
bound `(2/pi^4)^244`, and the complete cube energy bound. I also
checked the interaction regularity bound: the atom Cauchy coefficient
bound pays both derivatives; two complete 244-link sums cost 244;
`2ab <= a^2+b^2` gives the coefficient 488 in the chosen kernel.
The factor `exp(8a)` pays the fine/coarse distance offset. The local
kernel is treated through its nonnegative full-domain bound, including
canceled path averages, rather than an unproved global Hessian bound.

For the external probability input I opened the primary text:
D. Ruelle, *Probability Estimates for Continuous Spin Systems*,
Communications in Mathematical Physics 50 (1976), 189–194,
[Theorem 2.2 and Appendix](https://www.ihes.fr/~ruelle/PUBLICATIONS/%5B47%5D.pdf).
Its superstability assumption explicitly permits an additive constant
per site. The uniform curved-family and periodic-terminal-volume
extension is the separately recorded argument in the pinned
`curved_compact_marginals.md`; the new note checks the actual common
inputs needed there. This review does not pretend that the citation's
translation-invariant statement alone proves that extension.

The marginal coefficient is `c_g/4`; multiplication by the moment
of coefficient `c_g/8` leaves another Gaussian with coefficient
`c_g/8`. Thus the new normalized moment uses exactly

\[
 t_0=\frac{c_g}{8}
 =\frac{\alpha}{9842304\pi^2}.
\]

Its finite Ruelle constant remains the imported existence constant;
no numerical evaluation or sharper universal value is asserted.
The probability includes the same corrected full Pfaffian used by
the new strong-fermion contraction theorem.

## 4. Complete source cost and the scalar condition

The union of all assigned strong collars is integrated once under
the common Gaussian. Applying the coefficient-Gram bound to the
exponential of the sum gives `exp(C_f |Gamma|)`; multiplying separate
Gaussian averages would be false. Every original and retained source,
contact term, and scalar coefficient remains in that bound.

The soft-bad estimate uses one half of the new moment budget for
its factorial inequality and one half for the hypothesized scalar
factor. Its exact prefactor is

\[
 \left[\frac{k!}{(2t_0r^2)^k}\right]^{|B|}
 \le4^{-k|B|}\quad\hbox{when }k\le t_0r^2/2.
\]

The stated ceiling and coupling choices therefore give the declared
remaining penalty. The reference law is fixed with respect to marks
in this norm; differentiating that law needs the separate analytic
measure theorem.

Most critically, condition(33) is an additional global relative-energy
condition on the entire assigned scalar compensation. The exact
cancellation in equation(40) cannot be bounded by a coupling-independent
collar constant from compactness alone. The comparison

\[
 (D/g^2)/(g^{-1/4})=Dg^{-7/4}
\]

shows why that attempted estimate fails. The new result establishes
reference moments and their precisely conditional source application;
it does not establish this missing physical-input condition, a full
connected gauge logarithm, or C12/C13 completion. No new points are
supported by this review alone.
