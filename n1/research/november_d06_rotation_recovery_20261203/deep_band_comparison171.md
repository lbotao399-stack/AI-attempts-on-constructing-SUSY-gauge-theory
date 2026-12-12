# R171: the physical-radius clipped margin would pay the deepest smooth band

D06 Issue #300 / PR #303, operator Renko6626, original Wilson–Majorana
spatial P / thermal AP, parent abbd3db4a9f845e80dd41d786eb95eb55d5513ac.
This is an actual-law conditional reduction. The requisite clipped
margin on a physical tuned sequence is NOT currently known.
Main 46e4833947d6dbacaab3a176084274671ddeb27a, PR #449's
joint65_20261211/physical_1212/signed_radius.md, identifies this
physical-radius budget as one equivalent form of its strong criterion.

## 1. Pointwise smoothing excess, only a first power of v/u

For each paired singular value s, take g_v(s)=(s^(2ℓ)+v^(2ℓ))^(1/(2ℓ)),
ℓ a positive integer. Let D_{v,ℓ}=∏g_v(s_i),
M_u=∏max(s_i,u) be the exact original sharp clipped product, P the
oriented Pfaffian, u the larger comparison scale, and q=v/u≤1/4.
Set n=6V, ε=(2q)^(2ℓ)/(2ℓ). Then at every original Wilson field,
even at an exact zero pair,
\[
 0\le \frac{D_{v,\ell}-|P|}{M_u}
 \le 4q\,e^{n\varepsilon}+e^{n\varepsilon}-1.                  \tag{1}
\]
In particular when nε≤1 this is O(q+nε), with a numerical constant.

Proof: set a_i=s_i/max(s_i,u), b_i=g_v(s_i)/max(s_i,u).
For small s_i≤u/2, 0≤a_i≤b_i≤3/4 and b_i−a_i≤q by
g_v(s_i)≤s_i+v. Appending one small pair to products A,B
of the a_i,b_i changes their difference to
b_i(B−A)+(b_i−a_i)A≤(3/4)(B−A)+q, since 0≤A≤1.
Thus all small pairs collectively cost at most 4q regardless
of how many there are. For larger s_i>u/2, b_i/a_i lies in
[1,e^ε] from log(1+(v/s_i)^(2ℓ))≤(2q)^(2ℓ).
The large block product ratio is ≤e^(nε), and its absolute
product difference ≤e^(nε)−1, since the product of a_i is ≤1.
Combining the two blocks yields (1). No division by s_i
at a small or singular pair was used, and all determinant
weights are for the original seam.

Let Z_u^sharp, Z_abs, Z_v^{(ℓ)} be the corresponding positive
integrals with the original gauge action and Z>0 the real
signed partition. If \(\mathcal B_u=Z_u^{\rm sharp}/Z\),
then (1) bounds \((Z_v^{(\ell)}-Z_{\rm abs})/Z_{\rm abs}\) by
\(\mathcal B_u[4qe^{n\varepsilon}+e^{n\varepsilon}-1]\).
This gives the same bound (times a numerical factor) for the
difference of normalized expectations of unit bounded tests:
the smoothed law is exactly a mixture of the absolute law and
the normalized nonnegative excess. The connected two-test
difference costs additionally C||F||||G||; the signed
integral in log v of this law's ξ cumulant from 0 to v is
exactly that difference, regardless of pointwise cancellations.
It is NOT a bound on the integral of the absolute cumulant.

## 2. The same analytic path is seam insensitive in its resolved band

The no-winding argument in [rational seam band](rational_seam_band171.md)
extends to this *same* family. On the spectrum x=s²∈[0,L²],
log D=(1/(4ℓ))Tr log(Q^ℓ+v^(2ℓ)), and
ξ=∂_{log v}log D=(1/2)Tr f_{v,ℓ}(Q), where
f_{v,ℓ}(x)=v^(2ℓ)/(x^ℓ+v^(2ℓ)).
For v≤L/2 the roots \(z_j=v^2 e^{i\pi(2j+1)/\ell}\) are off
the positive real axis. Factor the scalar log as the sum of
the branch logs of x−z_j (conjugate pairs and the possible
negative real root), and
\(f_{v,\ell}(x)=\ell^{-1}\sum_j z_j/(z_j-x)\)
by differentiating the product. With y=1−2x/L² set
\(w_j=\sqrt{-z_j}/L\) with positive real part and
\(\theta_j=2\,\operatorname{asinh}w_j\),
\(r_j=e^{-\theta_j}\).
Then \(1-2z_j/L^2=\cosh\theta_j\) and
\(x-z_j=L^2(1-2r_j y+r_j^2)/(4r_j)\). On |w|≤1/2,
Re asinh(w)≥c Re w: start at i Im w, where the value is purely
imaginary, and integrate horizontally using the positive
uniform lower bound on the real part of (1+w²)^(-1/2).
So \(|r_j|\le\exp[-cv/(L\ell)]\) because
\(\operatorname{Re}w_j\ge(v/L)\sin(\pi/(2\ell))\).

The branch log has nonconstant Chebyshev coefficients −2r_j^k/k
(up to the branch constant, by evaluation at y=0), and the
resolvent z_j/(z_j−x) has coefficients from the Poisson kernel
with scalar prefactor −2z_j/(L² sinh θ_j), bounded by C v/L
since sinh θ_j=2w_j sqrt(1+w_j²). Complex terms combine to
give real polynomial approximants; the Chebyshev tail and
degree-d finite path comparison give logweight per-pair error
O(exp(−c d v/(Lℓ))) if d v/(Lℓ)≥1 and score error
O(ℓ exp(−c d v/(Lℓ))). Thus for fixed ℓ and
v0=(log N)^2/N_min, the full logweight and score agree across
spin seams up to superpoly, uniformly v∈[v0,u_end] with
u_end≤L/2 and v0≤u_end. Comparing normalized laws again uses
the logweight bound. None of this compares the original Pfaffian
sign or changes the observable at the cutoff.

## 3. Conditional consequence at the growing physical size

In the R160 geometry a=P/N∼N^-1/2 and N_min∼N, take the
main criterion's physical comparison radius u=λa, λ>0 fixed,
and ℓ=5. For the lower segment v≤v0, q≲a(log N)^2,
and nε=O(N^-1(log N)^20)=o(a(log N)^2).
A bounded \(\mathcal B_{\lambda a}\) on the same tuned physical
thermal sequence would therefore bound the absolute-law-to-v0
positive comparison error by O(a(log N)^2) on bounded tests.
The resolved analytic law above v0 may then change seam at
superpolynomial cost on the fixed tests. The actual thermal
Pfaffian sign cumulant still has to be paid, and also the
remaining resolved centered response to reach a chosen
positive endpoint. The effect on a physical H4 test carries
its actual norm/prefactors, not a claim that this bound alone
pays R160's true signed affine selector. On fixed physical
volume a∼1/N, the choice v0≪u does not follow; do not
extrapolate this scale comparison there.

Main currently pays its \(\mathcal B_u\) only on its explicit
strict/small subpole bands. One cannot infer the bounded
physical-radius margin on the tuned odd trajectory by a
continuation or from local conditional gap. Result (1) gives
a way to use that existing concrete open criterion without
assuming the much stronger polylog-scale signed clipping
margin or tiny tail disallowed for the simplistic R169 route.
