# R171: sharp positive Wilson clipping retains actual strong-link control

D06 Issue #300 / PR #303, Renko6626, original spatial P / thermal AP
Wilson–Majorana stencil and gauge action. Parent
abbd3db4a9f845e80dd41d786eb95eb55d5513ac. Frozen criterion
496b64b7c802cf87e13431a8b22630ea45a352a2; current main
46e4833947d6dbacaab3a176084274671ddeb27a. This compares two positive
cutoff laws on the original seam, not the physical signed law.

## 1. At most four pairs across any threshold per edited link

Keep A=-CD from R170. A single fundamental link replacement induces
a change in its two adjoint Wilson hopping blocks. If R,R' are the
two adjoint matrices, (R')^-1 R is in SO(3), hence has a real fixed
axis (the nonreal eigenvalues occur in conjugate pairs and det=1).
Thus rank(R'-R)≤2, and the reverse-link difference has the same bound.
The two directed blocks factor into this color difference and the
rank-two spin projectors (1±γ_μ)/2. Each block has rank at most four;
the embedded changes have total rank ≤8. The seam signs and the
onsite unitary C do not affect this rank. This is specific to the
literal SU(2) adjoint stencil, not an arbitrary 3-color matrix.

For matrices A,A' differing by rank ≤r, the ordinary singular
counts below any v>0 differ by ≤r: the span of right-singular vectors
of A below v has strict bound ∥A x∥<v∥x∥ for x≠0, and its
intersection with ker(A'-A) loses at most r dimensions. The
min-max test for A' bounds this intersection dimension by its
count below v. Reverse A,A' for the other inequality. The same
argument with ≤ gives the closed convention. Charge-skew
singulars occur in pairs at every field, including zeros;
therefore one Wilson link edit changes the paired count by ≤4.
For an arbitrary block B of variable links with its exterior held,
the oscillation of the count n_v over the entire fiber is ≤4|B|.
Apply layer cake to get the same bound for any monotone cutoff
score with values in [0,1] and a single-pair spectral argument.
No gap, favorable field event or assumed low density is needed.

## 2. Exact sharp/smooth endpoint tilt and single-link transfer

Put t=log v, h_t(s)=log max(s,e^t), and let J be any symmetric real
jitter law in [-δ,δ]. At s=0 take h_t(0)=t. Smooth at a fixed
scale by replacing h_t by E h_{t+J}(s); choose an even C∞ density
with compact support to use derivatives in §3. Pointwise in any paired
s>0 the logweight defect is
\[
 \phi_t(s)=\frac12\,\mathbb E (|J|-|\log s-t|)_+ .
\]
It follows by pairing J and -J in the hinge max. It is zero
off the transition shell |log s−t|≤δ and at s=0,
0≤φ_t≤E|J|/2≤δ/2, and its total variation as a function of s
is E|J| (rise and fall). Let Δ=∑_i φ_t(s_i).
Using counts and Stieltjes integration with φ_t(0)=φ_t(∞)=0
gives
\[
 \operatorname{osc}_{B}\Delta\le4|B|\,\mathbb E|J|.
\]
For a deterministic symmetric choice J=±δ this constant is
4|B|δ; for uniform box jitter it is 2|B|δ (the box law need not
be used for §3). This bound is an oscillation on one fixed
exterior, NOT a global ratio bound. The Radon–Nikodym derivative
of the normalized smooth versus sharp **conditional** density is
exp Δ divided by its sharp conditional mean. Its supremum to
infimum ratio is ≤exp(4|B| E|J|), as is the reciprocal ratio.
Any fixed-block Poincaré or log-Sobolev constant with the same
local gradient/Dirichlet form therefore compares by this factor.
For Poincaré, take the variance as an infimum over constants and
compare the energy by the infimum of the density; no squared
oscillation is needed. Transfer of any nonnegative one-link
moment upper bound costs at most the same factor.

Moreover, the sharp normalized conditional laws themselves at v,w
compare on the same fixed exterior by e^(4|B||log(v/w)|), as the
interpolated logweight difference has range at most that much by
the count bound and exact integration of the hinge derivative.
For fixed F,G on the fiber, at a.e. log v the conditional connected
covariance derivative is κ3(F,G,n_v). Its modulus is ≤4|B|
times sqrt(Var(F) Var(G)) under that conditional by holding the
centered score bounded. This does not estimate the held-exterior
law or its covariance between means.

## 3. Application at the R169 sliding floor: true singleton gap

Fix a nonzero constant δ≤1, a smooth symmetric jitter as above,
and real mass profiles |m_x|≤C/β. Use Hermitian H=γ5 D, which
has the same singular magnitudes as D (and A). The exact
smooth positive log determinant is (1/2)Tr l_u(H), where
l_u(s)=E log max(|s|,u e^J). On s≠0 its derivative is
f(s)=χ(|s|)/s, with χ(s)=Pr(J<log(s/u)); it is zero on the
low plateau and 1/s beyond u e^δ. Subtract the rational
r(s)=s/(s²+u²). The remainder g=f−r satisfies
|g(s)|≤C z(s), |g'(s)|≤C u²/(|s|+u)^4 for
z(s)=u²/(|s|+u)^3. Outside the transition this is the explicit
rational difference (or −r); within, fixed δ and smoothness give
the asserted u powers. With w(s)=1/(|s|+u),
\[
 |g^{[1]}(s,t)|\le C(z(s)w(t)+w(s)z(t)).
\]
Indeed for max(|s|,|t|)≤2u the derivative bound suffices. Otherwise
if |s−t|≥max(|s|,|t|)/4 use the two pointwise bounds divided by
that difference; in the complementary case the segment has
comparable size throughout and the derivative bound suffices.

This checks the exact input to the rooted first and second trace
bounds of R134/R169 for this smooth floor, without needing a
Chebyshev approximation for a single-link form. Their comparison
uses the Wilson positive kinetic operator W and the resolvent
of H, never a gap of H. The original real seam can be carried:
scalar Wilson-Laplacian heat kernel domination takes absolute
values of the orthogonal hops, and the real-part, local rank
and rooted direction arguments are unchanged. Thus, for
u=β^(-1-γ), fixed 0<γ<1/2, the logweight force on a link is
O(β^γ), and the smooth Hessian bound is
O(β^(2γ)(1+log β)); these are o(sqrt β), o(β), respectively.
At any strong fixed exterior of the first-mask type
(pure vMF staple norm at least 3/8; at most 6), the R169
one-well argument supplies gap cβ and the thermal squared
angle O(1/β) about the pure mode for the smooth conditional.
Section 2 now transfers both to the **exact nonsmooth
sharp clipped positive conditional** at the same u,
uniformly on these exteriors and at the same seam.
This is a deterministic conditional supplier and does not
require exponentially small signed exceptional fields. No
uniform gap for arbitrary exteriors, volume-sized block,
true signed law, native tuned hierarchy, or held H4 follows.
