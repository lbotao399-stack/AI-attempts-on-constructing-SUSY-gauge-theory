# R166: true retained Wilson curvature comparison and a strong one-link gap obstruction

Original Wilson–Majorana D06 Issue #300 / PR #303; operator Renko6626;
native ChatGPT GPT-6 Astra actual_second166. Input
1556255a724f3fecfb8132915f79cfef0457a1c2, frozen acceptance
496b64b7c802cf87e13431a8b22630ea45a352a2. Use R165 retained_gauge_schur165.md
46278eb57ea0f650b9123cbc93c4525967306aef, retained_fermion_hessian165.md
8cee5ac717ed2d3facd0214323414b976f412643, F4 coloring in mask_gap_review154.md
6f163c716e4761f1edce4de00e525286f8649507, and true moments in
center_quotient_covariant_transport.md cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9.
The measures are the actual R163 positive clipped law `mu_*` and its
exact mask marginal. No signed conditioning, Codex or route change.

## 1. Away-flat comparison to a covariant curl Schur

Fix a strong first mask exterior y. At U=(y,b(y)) the active links are
the exact Wilson staple minima. For a product-geodesic real tangent z on
all links, write an oriented plaquette product P as its four oriented
factors multiplied in order. Dressed imaginary quaternions w_j are the
oriented tangent factors transported by the prefix of P; traversing a
stored link inversely replaces its left tangent a by -Ad_{U^-1}a.
Then |w_j|=|z_e| and P(t)=(prod_j exp(t w_j))P. Put
D_U z=sum_j w_j (on this face), c=Re P, v=Im P, I=1-c. The genuine
single-face Hessian of the negative half-trace Wilson energy equals
```
 c |D_U z|^2 + 2 v · sum_{j<k}(w_j × w_k).
```
Indeed the scalar part of the second derivative of the exponential
product is -|sum w_j|², while its imaginary part is precisely the
displayed sum of ordered cross products with coefficient 2. Multiply
by P and take minus its real part. Therefore the difference from the
positive quadratic |D_U z|² is bounded absolutely by
C w_p sum_{e in p}|z_e|², where w_p=I_p+|Im P_p|.

Write S for the first mask and a for a fixed held tangent, u for the first
mask tangent. Let M_U(a)=min_u sum_p |D_U(a,u)_p|², the covariant linear
quadratic at the actual U; it is not asserted equivalent to flat curl.
Let C(y) be the classical minimized Wilson action of R165. By the exact
Schur identity there, beta^-1 Hess C(a,a) is the minimum over u of the
actual beta-normalized Wilson Hessian at U. Within S both minimizations
are independent star solves: no plaquette contains two active links;
the active diagonal blocks are 6I in the curl square, and |B_e|I in
the genuine Hessian. For either minimizer the tangent norm at e is
at most C(sum_{p ni e} sum_{f in p held}|a_f|²)^1/2, by the strong
denominator, bounded incidence, and uniform bounded off-diagonal face
coefficients. Evaluate each competing form on the other's minimizer.
One obtains the deterministic inequality
```
 |beta^-1 Hess C(a,a) - M_U(a)| <= C E_w(a),
 E_w(a) = sum_p w_p sum_{f in p held}|a_f|²
        + sum_{e in S} (sum_{p ni e} w_p)
                       (sum_{q ni e} sum_{f in q held}|a_f|²).
```
For the **full** actual retained negative log density V_eff add
C H/beta times ||a||² to the right-hand side, H=(1+log beta)^2,
by R165 entropic and true fermion Hessians. This weights by curvature
on the staple-minimized field, not by curvature of the original active
sample, and does not compare with a fixed entire-volume flat field.

An annealed version for a fixed held tangent with deterministic coordinate
norms is bounded by C(beta^-1/2+H/beta)||a||², in expectation against actual
held law with strong-event indicator. In fact the original R84 single-face
true moment gives E |1-P_p|=O(beta^-1/2) (comparison to mu_* for this bounded
test; |1-P|²=2I). Given a strong exterior the genuine single-link conditional
is a bounded tilt of its vMF reference, uniformly in all other active
links, so E[|U_e-b_e| | y]≤C beta^-1/2. A plaquette reads at most one
such edited link and quaternion telescoping bounds its matrix displacement
by that link displacement. Since w_p≤2|1-P_p| this proves the asserted
weighted expected error using finite incidence. Nothing here yields a
small quadratic form on a random low-mode test concentrated on curvature
defects or beats a power of lattice spacing.

At the exterior with exactly one retained link set to -I and all others
+I, the affected six stars each have five fixed positive pieces and the
one negative piece; the six first links are distinct. Other first
staples have norm 6. The exact active minima are +I. Vary the flipped
retained link in any unit product-geodesic direction. Each affected norm
is sqrt(26-10 cos t), its first derivative zero and second derivative
5/4. Thus the classical Hessian along this direction is exactly
-15 beta/2, and the integrated pure-gauge Hessian exactly
-(15 beta/2) E_{vMF(4 beta)} c. The full actual V_eff adds O(H).
However the adjoint transports along central links are identities, and
M_U on this single direction equals the flat value 6(1-1/6)=5.
Therefore even in the normalized spectral regime no uniform vanishing
relative error comparing to a **same-field covariant curl** follows just
from the first staples being strong.

## 2. Exact second-link conditional with angular diffusion of order one

Use the first F4 color 0. Denote by e the retained link with base 0
and positive axis 1 (axis labels 0,1,w,w+1; e has color w). Take e
to be the only further free link after exact first-mask integration.
Fix all other held links at +I, except for three -I stored links
parallel to e with bases +e_0,+e_2,-e_2. They are not color 0.
At each face containing e the first color occurs once. That first-color edge's other
five incident plaquettes are all positive at the all-positive active
extension: in the three flipped cases the minus link is opposite e
on the corresponding face and each other affected first star is as
listed below. The exact resulting roster is
```
first staples affected by e or the three fixed flips
  3 with B_e'(U)=5I + U^{+/-1}
  3 with B_e'(U)=5I - U^{+/-1}
 11 with B=4I
  2 with B=2I
all other first staples are 6I
```
The displayed +/-1 power may vary by face and orientation, irrelevant
to each norm. This finite roster is obtained by tracing each face from
one changed link and then the first-color edge of that face, collecting
only distinct first stars, and substituting the remaining six plaquettes
of each such star; see exact companion script. This is an infinite
local calculation: each coordinate of any stored link read lies between
-3 and 3, so all even N>=8 give the same stencil (lower even N=4,6 also
replayed exactly). The sufficiency of this finite roster follows because
no further star contains any changed link in any one of its six plaquettes.
All first staples are bounded below by 2 for **every** choice U of e, with
the affected variable stars bounded below by 4. There are no held-only
plaquettes since color 0 hits each plaquette once.

Writing x=Re U, the actual pure-gauge retained one-link density relative
to Haar is exactly proportional to
```
 [Z_vMF(beta sqrt(26+10x)) Z_vMF(beta sqrt(26-10x))]^3 .
```
Spherical vMF Laplace bounds c exp(k) k^-3/2 <= Z_vMF(k) <= exp(k)
for k≥1 follow by integrating in a geodesic cap of radius k^-1/2
for the lower bound. The sum sqrt(26+10x)+sqrt(26-10x) is strictly
decreasing in |x|, by its squared form 52+2sqrt(676-100x²).
Thus the probability of |x|>=1/2 is exponentially small in beta,
comparing the density upper bound there with its lower bound on the
positive-Haar-mass slab |x|≤1/4. The actual fermion multiplier does
not change this conclusion. The exact F_eff of R165 is a conjugation
class function of U on this exterior since every other held link is
central and the integrated gauge transformation preserves Haar. Its
gradient at U=I vanishes by the full adjoint conjugation symmetry.
The R165 strong-exterior bound on its Hessian holds around every U on
this sphere, so integrating along length≤pi geodesics gives
osc F_eff ≤ C H=o(beta), uniformly in N and the admitted scalar profile.
The tail bound remains C beta^9 exp(CH-c beta).

In the true retained conditional the same conjugation symmetry gives
E Im(U)_1=0 and Var(Im(U)_1)=(1/3)E(1-x²)≥c. The same function has
spherical gradient squared bounded by 1. Its Rayleigh quotient for
the true single-link retained *diffusion* is at most C independent
of beta. This refutes a uniform lower bound c beta for the second-step
one-link gap assuming only the original first staples stay strong.
It is not a lower bound on global decorrelation time, nor an obstruction
to a joint second-mask gap by a different argument, nor a physical
D06 or mass-source counterexample. This exterior is an explicit
exceptional configuration; there is no assertion about typical retained
exteriors. On compact finite tori the conditional is the canonical
continuous positive density, not an unspecified conditional version
at a zero-probability point. Continuity also excludes an a.e. uniform
c beta bound if one demands it over all originally strong exteriors:
for each finite beta the same bounded test Rayleigh quotient persists
on an open neighborhood of the explicit exterior, whose finite-volume
positive retained density gives it positive (possibly tiny) measure.
