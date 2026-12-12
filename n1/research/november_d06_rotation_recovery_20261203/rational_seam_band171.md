# R171: a same-family smooth spectral path localizes the spin seam defect

D06 Issue #300 / PR #303, operator Renko6626. Parent
abbd3db4a9f845e80dd41d786eb95eb55d5513ac. Original thermal AP/P
Wilson gauge stencil and adjoint gluino, including complete original
signed normalization at the endpoint. The smooth family below is
not automatically any earlier all-AP sharp or polynomial measure.

## 1. Exact rational family and resolved-band seam comparison

For a spin-seam convention S and at each fixed gauge field use
Q_S=A_S A_S*, where A_S=-CD_S, with paired singulars s_i(S),
and ∥A_S∥≤L fixed. Let
\[
 D_{v,S}=\prod_i\sqrt{s_i(S)^2+v^2},\quad
 f_v(x)=\frac{v^2}{x+v^2},\quad
 \xi_{v,S}=\frac12\operatorname{Tr}f_v(Q_S).
\]
Then log D=(1/4)Tr log(Q+v²), and its log-v derivative is ξ.
The normalized positive law ν_{v,S} uses the original bosonic
weight times D; when Z_abs,S>0 it tends to the original |P_S| law as v↓0.
For bounded v-independent F,G,
∂_{log v} C_{ν_v}(F,G)=κ3_{ν_v}(F,G,ξ_v).
The integrated limit down to zero is absolutely convergent at
each finite volume with Z_abs>0 by the positive log-pressure
identity ∫Eξ dv/v=log Z_v−log Z_abs. This uses no sharp/smooth
intermediate-law comparison.

For x∈[0,L²], put y=1−2x/L²,
θ=2 asinh(v/L), r=exp(-θ). The exact Chebyshev series are
\[
 \log(v^2+x)=\log\!\frac{L^2}{4r}
                 -2\sum_{j\ge1}\frac{r^j}{j}T_j(y),\qquad
 f_v(x)=\frac{v}{\sqrt{L^2+v^2}}
                  \left(1+2\sum_{j\ge1}r^jT_j(y)\right).
\]
The first follows from expanding log(1−2ry+r²); the second
from the Poisson kernel, or the derivative in log v divided
by two. For 0<v≤L and Dv/L≥1, truncating at degree D
gives errors ≤C exp(-c Dv/L) in both functions:
for log use (D+1)^-1/(1−r) times the exponential,
and for the score use v/(sqrt(L²+v²)(1−r)).

On a torus with shortest period N_min, the diagonal site
trace of every degree-D polynomial in Q_S is **literally
the same for all spin seams** if 2D<N_min: each summand is
a closed path of length ≤2D in the original one-hop A,A*
stencil, and such a path has zero winding in every direction.
It may cross the coordinate cut but crosses it evenly (seam
signs commute with all blocks). Here site dimension is 12.
With D=floor((N_min−1)/2), uniform pointwise at the same U,
\[
 |\log D_{v,S}-\log D_{v,S'}|+
             |\xi_{v,S}-\xi_{v,S'}|
       \le C V e^{-c N_{\min}v/L}.
\]
The analogous site score error is ≤C e^{-cN_min v/L}.
In contrast to comparing scores alone, the logweight bound
also compares the **normalized rational laws**: their
density ratios are in exp(±2ε), ε=C V e^{-cN_min v/L}.
This does not use a bound on the original thermal signed Z.

On refining tori with comparable lattice side lengths,
take v0=(log N)^2/N_min (fixed L absorbed in constants).
For all v≥v0 up to any bounded u≤L, normalized covariance
and centered ξ differences between the two rational families
are superpolynomial even after multiplication by any fixed
polynomial source/weight costs. To check the cumulant statement,
expand the five centered-moment terms; ∥ξ∥∞≤6V and ∥ξ−ξ'∥∞≤ε,
and each law change costs O(ε) by normalized density comparison.
The integral over [v0,u] costs only O(log N). In the R160
geometry a=P/N∼N^-1/2, N_min∼N, this includes v of order a
and the high analytical floor u, with remaining band
v0=o(a). No uniform transfer as v↓0 is implicit.

## 2. Exact even comparison and angular simplification

In original seam S let σ=sign P, s=E_abs σ=Z/Z_abs>0.
For fixed bounded original gauge F,G, R170's exact sign
term is \(\mathcal S_S=\kappa_3^{\rm abs}(F,G,\sigma)/s
-\operatorname{Cov}_{\rm abs}(F,\sigma)\operatorname{Cov}_{\rm abs}(G,\sigma)/s^2\).
Thus for any other seam S', up to the explicit high-end
and high-band errors (superpolynomial under the above budgets),
\[
 C_{P_S}-C_{\nu_{u,S'}}
 =\mathcal S_S
  -\int_0^{v_0}\kappa_3^{\nu_{v,S}}(F,G,\xi_{v,S})\,dv/v
  -\int_{v_0}^u\kappa_3^{\nu_{v,S'}}(F,G,\xi_{v,S'})\,dv/v .
\]
All F,G must be the same, independent of v; otherwise
differentiate their covariance as well. Neither surviving
integral nor the original sign term is bounded by this result;
only the change of seam in the resolved analytic band is paid.

For a translation-covariant pair F_x,G_y and fixed periodic
displacement weights w_h with ∑w_h=0, put B=∑w_h F_0G_h.
Then ∑w_h C(F_0,G_h)=E B exactly in every
translation-invariant law above, including the original
signed one. The split reduces the sign correction to
Cov_abs(B,σ)/s and each path integrand to Cov_ν(B,ξ_v).
The rational/spin-seam laws really are translation invariant
for homogeneous m and covariant Wilson observables: shifting
the seam is restored by scalar site signs in the fermions;
the gauge action is translated, singular values are unchanged,
and the oriented Pfaffian is unchanged: 12 components per site
make both the restoring sign matrix and site-block permutations
have determinant +1.
No permutation exchanging AP/P directions is asserted. If
the exact weight sum is not zero, keep the disconnected
product times that residual sum, or justify changing the test.
A marked affine variation breaking translations requires
its own derivative and contact terms; this is NOT a
substitution for the actual R160 W_b(-A_t+I_0) held target.

## 3. Exact failure for sharp microscopic score on one true field

In the flat link field with m=0 and equal sides N≥3, the Wilson
singular squared at momentum p is
\(2\sum_i x_i+2\sum_{i<j}x_i x_j\), \(x_i=1-\cos p_i\).
This is strictly increasing in each coordinate x_i.
With x=1−cos(π/N), thermal AP/P minimum is 2x;
it is attained only by the two temporal momenta ±π/N and
zero spatial momenta. Spin × color gives 24 singular slots,
i.e. 12 pairs. The all-AP minimum is 8x+12x². Pick v²
strictly between 2x and the smaller of the next AP/P value
and the all-AP minimum. The same flat Wilson field has
sharp n_v(AP/P)=12 but n_v(all-AP)=0. For N=3 one can set
v²=2, since the first squared eigenvalues are 1,1,4 in
AP/P, and all-AP minimum is 7. This proves a pointwise
failure of sharp trace seam transfer at v of order 1/N;
it is not a nonzero averaged H4 or physical seam
obstruction, and at growing physical size 1/N is not a.
