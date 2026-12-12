# R169 independent rate and scope audit

D06 Issue #300 / PR #303, original Wilson–Majorana. Signed:
native Dot independent analytic audit, r169_cutoff_review. Reviewed
sliding_cutoff169.md blob a5aadf6bb540a1ae880db9ad7bf480acb6eeef2c
for the §2–§4 sliding-cutoff argument. §1 states the separately pinned
original-thermal endpoint result; it is not used in the gap derivation.

**Verdict.** The stated rates and positive clipped conditional gap extension
hold on the specified real-profile/strong-mask branches, for fixed
0<γ<1/2 and u=β^{-1-γ}. No near-pole signed calibration, no global
prior gap, no retained covariance estimate, no H3 or D06 closure follows.

**Spectral cutoff.** With d=β^{-γ}, repeat the twice-iterated identity
from R134 on B0=D+i u γ5 and B+=B0+δI, δ=(c0+1)/β. Their inverse
sandwich terms cost 1, δβ, δ²β/u respectively. Moving the final γ5
only uses its unitarity/commutation with A. The last cost is O(d^-1)
even at a zero eigenvalue. For low band j=0 and upper bands at 2^j u,
the projector form estimate is O(2^j u+β^-1). Multiplying by
u²/(|s|+u)^3 yields O(2^-2j+d^-1 2^-3j), while multiplying by
1/(|s|+u) gives O(1+d^-1 2^-j). Thus the two operator sums are
O(d^-1), O(log(β/d)+d^-1). Use the R134 divided-difference inequality
and trace Hilbert–Schmidt pairing; one needs the sandwich operator
bounds, not entrywise spectral estimates on the fermion Hessian.
The endpoint trace bound for the link acceleration is O(d^-1);
A^-2 insertion into the local stencil costs O(logβ). The resulting
H_d=O((d^-2+d^-1 log(β/d)) logβ) is o(β). The rooted
one-coordinate force O(d^-1) is o(√β). At γ=1/2 neither simple
little-o assertion is justified by these upper bounds.

**Finite read.** In the angular convolution construction the smoothing
margin is proportional to u; n=ceil(β log(2+β)) boxes each have
half-width O(u/n). Derivatives of the tan kernel on the forced
support cost k!(C/u)^(k+1), so Leibniz gives ||G^(n)||≤(Cn/u)^n.
At R=ceil(Ln/u), L>C fixed, the C² Chebyshev tail is bounded by
C R⁵(C/L)^n up to fixed constants. Since R is polynomial in β, the
tail is exp(−cβ logβ), and the actual finite read is
O(β^{2+γ} logβ). Markov factors at spectral endpoints do not change
the read rate. This is an upper bound, not a lower bound on the optimal
polynomial degree.

For the wider tolerance d≫√(logβ/β), the d^-2 logβ term is o(β);
the other term is at most O(√β (logβ)^(3/2))=o(β) since
log(β/d)=O(logβ).

**First mask.** Dividing each normalized singleton log potential by
β, the perturbation is C²-small in derivatives (values can be anchored
at the staple mode). Apply the sphere cap/Lyapunov proof to the true
singleton, not an exponential density ratio of size exp(O(d^-1)).
For moments, at angular distance θ from the gauge mode the base drop
is ≥cβ θ² and the actual tilt is ≤Cd^-1 θ. The normalization lower
bound integrates the β^-1/2 cap, and completing the square in a
Gaussian upper bound costs exp(O(d^-2/β))=O(1). Hence E θ²≤C/β.
R154's integrated mixed Hessian inequality loses at most 2H_d,
uniformly in mask size. This proves a conditional diffusion gap
under the positive weight; it is not a spectral gap of the physical
transfer operator.

**Fixed coherent second mask.** The exact first quotient differentiated
in one held link reads only boundedly many first staples. A derivative
of size O(β) multiplies the difference of radial cosines
O(β^-1), and the aligned original fermion force is O(d^-1), so the
effective perturbation is still O(d^-1) per link. Apply the same
Gaussian-tilt estimate about the exact reference mode; the pointwise
upper and lower quadratic drops in R168 are sufficient. For the joint
second gap, the reference factorizes on the certified fixed branch,
the true Hessian perturbation is O(H_d), and the R154 argument uses
the genuine singleton gap. In the two normalizer Hessians, local
acceleration times the one-link force is absorbed in H_d; the
fermion first-score variance uses H_d²/β=o(H_d). The centered gauge
expectation differences and gauge score variances use the same
second moments. The argument does not differentiate an adaptive
threshold or infer a second-mask inequality where the strong
coherent-branch hypotheses fail.

**Scope.** Shrinking u does not by itself produce a physical near-pole
no-mark gap, a complementary-comass bound at the new mass, or a
signed expectation comparison. Each such claim needs separate proof.
An exceptional **clipped comass** upper bound also pays the omitted
physical absolute exceptional weight pointwise. The good-event
absolute-weight match and physical sign there are both needed before
normalizing. No GitHub operation or Codex used for this audit.
