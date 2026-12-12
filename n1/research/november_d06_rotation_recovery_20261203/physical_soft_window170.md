# R170: a finite-range filter isolates the genuinely soft original odd source

D06 Issue #300, PR #303, original spatial-periodic/temporal-antiperiodic
Wilson–Majorana, operator Renko6626, native ChatGPT Astra. Exact input
2330906e7d211c0c1eeb0da0b78c09c4d8909ee1, frozen acceptance
496b64b7c802cf87e13431a8b22630ea45a352a2. Read the original separated
source and endpoint at 5884e998493c44981587568f31c21cfe000da252,
R169 signed_gap_invoice169.md, and the recent main signed source audit at
b269cb361075db617fe1ebf15dbb9d66de2fc45b. This is an exact finite-volume
decomposition plus a quantitative conditional reduction, not proof of
the actual tuned average sign, physical odd lower, or D06.

## Original finite polynomial and filter

Let A be the actual complex skew matrix in the Berezin exponent,
A=-CD in main's convention, with the original unitary onsite charge
C and seam. Preserve the original fixed Berezin prefactor and orientation;
P is the real vacuum coefficient; Z=∫P exp(-E)>0 and
Z_abs=∫|P| exp(-E). The exterior source convention is chosen so that on
invertible fields the undivided polynomial is T=P exp(q_{A^-1}), where
q is the skew quadratic form on the source variables. Ordered row
coefficients differ at most by the same fixed degree-sign on both sides.
At singular fields T is defined by the original Berezin integral.
The charge does not affect the singular pairs or one-hop kernel range.
Bound ∥A∥≤L uniformly (dimensionless masses bounded); take 0<u<L/2.

For integer M≥1 set
\[
 p_M(x)=\frac{T_M((L^2+u^2-2x)/(L^2-u^2))}
                 {T_M((L^2+u^2)/(L^2-u^2))},
 \qquad b_M(x)=(1-p_M(x))/x.
\]
Here T_M is the Chebyshev polynomial, p_M(0)=1, and b_M is a
polynomial of degree ≤M−1 with the indicated continuous value at zero.
The hard skew kernel H=A* b_M(AA*) has EXACT site range ≤2M−1.
No bound on the singular minimum is used. Indeed A and A* have range
one, product ranges add for periodic distance, and seam signs do not
alter ranges. With unitary skew factorization A=U⊕(s_i J)U^T,
H=bar(U)⊕[-s_i b_M(s_i²)J] U*, so H is skew, original gauge covariance
is retained, and no phase or frame is chosen in the operator definition.

Put θ=log((L+u)/(L−u))≥2u/L. For u²≤x≤L² the numerator of p is
at most one in absolute value and its denominator is cosh(Mθ).
Consequently |p_M(x)|≤2 exp(−Mθ); on [0,u²] it decreases from 1
and is nonnegative. On this interval |p'_M(x)|≤M/(Lu): T'_M(cosh v)
=M sinh(Mv)/sinh v is nondecreasing for v≥0, as the quotient equals
∑_{j=0}^{M−1} exp((M−1−2j)v) with plus/minus terms paired; evaluate at θ
using sinh θ=2Lu/(L²−u²) and tanh(Mθ)≤1. Thus for s<u,
|s b_M(s²)|≤min(Ms/(Lu),1/s)≤sqrt(M/(Lu)). These are operator norm
bounds by the same unitary congruence; no volume factors are hidden.

Define the cutoff inverse B in this functional calculus to be exactly
A^-1 in each singular pair with s≥u and H in each pair with s<u.
Equivalently B=H+E_u, where E_u=A* f(AA*) with
f(x)=p_M(x)/x times the indicator x≥u², with value zero below threshold.
Thus
\[
 ∥B∥≤K:=\max(u^{-1},\sqrt{M/(Lu)}), \qquad
 ∥E_u∥≤2u^{-1}e^{-2Mu/L}.
\]
A mode exactly at u belongs to the high block; this is Borel at pair
crossings. No derivative of a sharp spectral projector is claimed.
A smooth version replaces the indicator by any smooth χ(x) with values
in [0,1], zero through u² and one from 4u² onward. Use K_smooth=max(2/u,sqrt(M/(Lu))) instead of K;
the error E_u bound is unchanged and the support statement uses
s_min<2u. Indeed on s≥u the scalar B is a convex combination of
the original inverse and H, both bounded by 2/u there since |p|≤1.
This filtering uses the original matrix, not the positive all-AP law.

## Exact soft residue and bound

Define T_erase=P exp(q_B) and R=T−T_erase (finite exterior polynomials),
including zeros of P. T_erase is zero at a singular field (B is
bounded there); R then retains the undivided original polynomial,
including exact zero-mode saturation. If no pair has s<u, B=A^-1,
so R is identically zero. Nonzero R is therefore supported on the
actual original event s_min<u (or <2u with the smooth cutoff),
with the same Pfaffian sign and Z, not a signed or positive fit of
the soft modes. Invertibly R is precisely the terms with at least
one copy of the unscreened residual kernel A^-1−B in the exterior
expansion, with this residual supported spectrally below u (or 2u).
The undivided definition is needed at zeros.

Give an odd number of unit-norm linear rows in each of two periodic
regions L_1,L_2 at distance d>2M−1. Each Wick matching for their
coefficient of T_erase crosses once or more; the H cross block is
exactly zero, so one contraction is ≤2u^-1 exp(−2Mu/L), all others
≤K. For the same gauge spectator g and fixed total degree 2k,
\[
 \left|\frac{\int g[T]_{LR}\,e^{-E}}{Z}
       -\frac{\int g[R]_{LR}\,e^{-E}}{Z}\right|
 \le 2(2k-1)!! \|g\|_\infty K^{k-1}u^{-1} e^{-2Mu/L}\frac{Z_{abs}}Z.
\]
Every coefficient is well-defined on all original fields. Finite sums,
gauge-dependent row factors, spectators and physical rescalings
cost their explicit polynomial norm/count factors. The proof is
pointwise in the rows and law, and also applies with spatial smearings
inside the two regions. It makes no sign claim about an inserted word.
No norm of a rare inverse, clipped determinant margin, or absolute
source moment is assumed here: the error uses only the vacuum mean
sign Z/Z_abs. This is a different invoice from rough cross subtraction.

For M=floor(d/2), with d≳1/a and d≤O(N), u^-1 polynomial and
u/(a log N)→∞ give superpolynomial error if Z_abs/Z is polynomially
bounded; more generally the displayed error gives the exact required
log pressure budget. Thus if an original fixed source is known
to have inverse-polynomial odd–odd propagation, and the vacuum
mean sign is not too small on that sequence, the signed, unchanged
normalization must retain a genuinely low-singular response of at
least inverse-polynomial magnitude. Equivalently, without a mean-sign
bound, eliminating that response would require the displayed
exponentially expensive Z_abs/Z (relative to polynomial factors).
The case u∼a log N yields specified finite powers, not automatically
superpolynomial. This argument does not say every soft eigenvector
is physical, that the soft subspace has bounded rank, that its
source response satisfies the H4 estimate, or that a tuned mass
trajectory exists.
