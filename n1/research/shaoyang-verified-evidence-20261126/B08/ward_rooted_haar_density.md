# Actual central rooted-Haar Jacobian at N=42

This replaces one unspecified central density term with an explicit determinant, local radius and error, not the integrated finite-g or #149 claim. Pins: [rooted quotient coordinates and Haar value](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e369aa13006958f7e156467b556666ae04b7051a/n1/weak_coupling_measure.md#L16-L30), imported explicitly in [the Wilson compact cone at PR81 head 43e9be57](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/README.md#L27-L57). The first pin uses the same **gauge/Haar chart**; no heat-scheme fermion factors from that document are imported into the physical thermal Wilson measure.

## Exact pullback in the actual saturation chart

Orient all four forward links at each site. Write things first at the identity central sector and take its fixed rooted vertex. Each of the other fifteen central sectors differs only by multiplying specified links by central signs. Let G be the rooted gradient map (G X)_e=X_source−X_target, with X_root=0, and W=ker G^T in link Lie coordinates. W is precisely constants plus the orthonormal mean-zero transverse space in the pinned proof; for Lebesgue coordinates take the original twelve unnormalized constant coefficients and an orthonormal Y basis. With generators T_i=−i sigma_i/2, let a_e be that actual constant+Y field and write the saturation map

$$
 \Psi(g,a)_e=g_{\operatorname{source}(e)}\exp(a_e)g_{\operatorname{target}(e)}^{-1}.
$$

Right-trivializing gives the actual derivative at g=1, acting on rooted X and tangent v∈W:

$$
 M(a)(X,v)_e=X_{\operatorname{source}(e)}
            -\operatorname{Ad}_{\exp(a_e)}X_{\operatorname{target}(e)}
            +J(a_e)v_e,\qquad
 J(a_e)=\int_0^1 \exp(t\,\operatorname{ad}a_e)\,dt.
$$

Equivariance gives the same magnitude at every g using invariant group volumes. The quotient density of rooted coordinates relative to its origin is **exactly** |det M(a)/det M(0)| on an injective saturation chart; the equal constant Haar factors divide by the normalized rooted site Haar. At zero this reproduces the pinned density (16 pi²)^(-(3V+1)) V^6 (det Delta_root)^(3/2): the twelve constant columns have length sqrt(V), the transverse columns unit length, and three colors give the rooted gradient cofactor. In longest-row variables, ordinary polar factors r² dr dOmega and r³ d³u multiply this exact smooth density, followed by the perpendicular dilation Jacobian (g/r)^6. Thus the ratio to the leading r⁵-coordinate density is unchanged by the rigid-coordinate substitution (away from null-volume row ties).

## An explicit no-double-coverage radius

For a,b∈W with max_e |a_e|, |b_e|≤R=10^(-11) and related by a rooted g in the same central sector, choose a shortest path from the root to each site (≤84 links at N=42). Products of fundamental matrices imply ||g_x−I||≤84R, since each compared edge pair costs at most R in fundamental operator norm. The principal generator logarithms k_x of g_x satisfy |k_x|≤pi||g_x−I||≤264R, by 2 sin(|k_x|/4)≥|k_x|/pi for |k_x|≤2pi. The path and logarithm cross no branch cut. Write K=max |k_x|.

For each e consider b_e(t)=log(exp(t k_x)exp(a_e)exp(−t k_y)) for 0≤t≤1. Its norm is ≤R+2K by the bi-invariant product-path length bound. Since ||J(w)−I||≤|w|/2, ||J(w)^(-1)−I||≤|w| for |w|≤1. Right trivialization and the adjoint norm bound therefore give

$$
 \left|\frac d{dt}b_e(t)-(k_x-k_y)\right|
 \le (2R+3K)(|k_x|+|k_y|).
$$

The left endpoint is a_e and the right endpoint b_e. Both are W-orthogonal to Gk. By projecting out W and summing the link errors, ||Gk||≤4(2R+3K)||k||; this factor four comes from eight endpoints per site and (a+b)²≤2(a²+b²). A rooted path Cauchy–Schwarz estimate also gives

$$
 \|k\|^2\le84(V-1)\|Gk\|^2,\qquad
 \sqrt{84(V-1)}<16168 \quad(N=42).
$$

It follows that ||Gk||≤51349568 R ||Gk||. At R=10^(-11) the factor is strictly less than one, proving g=1 and a=b. Distinct central sectors in these balls are disjoint up to gauge: a directional cycle holonomy stays within NR/2 of its assigned central sign by fundamental product telescoping, and different signs are distance two apart. This proves injectivity of the sixteen actual saturations at the stated small radius. It does not certify the measure of their complement or how much of any larger normal tube lies in them.

## A numerical relative density bound

Use orthonormal link coordinates in the determinant ratio: precondition the rooted gauge columns by (G^TG)^(-1/2), and re-scale the twelve constant directions to unit length. Then M(0) is orthogonal. Let X=M(0)^(-1)(M(a)−M(0)) in these preconditioned coordinates. An incoming-site map sending X to the value at each target has norm two since every site has four incoming links. Let S=16168, k_1=2S+1/2=64673/2, k_2=S+1/6=97009/6. Directly from the adjoint and J integral Taylor remainders,

$$
 \|X\|\le k_1R,\qquad \|X-X_1\|\le k_2 R^2,
$$

where X_1 is the first homogeneous link Lie term. Specifically ||Ad(exp a)-I||≤R, its post-linear remainder≤R²/2, and the corresponding J errors are ≤R/2 and ≤R²/6. The linear trace is exactly zero: the preconditioning, W bases and M(0)^(-1) may be chosen color-blind, while every first link variation is one traceless real 3×3 adjoint generator. Tensor factorization makes every term in Tr X_1 vanish regardless of the nonconstant link geometry.

For k_1R≤1/2, the log determinant series yields positive orientation and, with n=12V real link directions,

$$
 |\log (J_{\rm Haar}(a)/J_{\rm Haar}(0))|
 \le n\left(k_2+\frac{k_1^2}{2(1-k_1R)}\right) R^2
 \le 39045514125779280\, R^2.
$$

The density notation J_Haar here is a scalar; it is distinct from the link differential J(a_e). At R=10^(-11) the resulting absolute **relative** density error is <1/250000 (4×10^(-6)); use exp(u)−1≤u/(1−u) for the computed u. This bound applies to all actual rooted transverse fields and constants whose combined link coefficient max_e |a_e| is within the ball; the same is true at each central sign. It gives a quantitative piece of the fixed-N central remainder, not an integrated vacuum or source margin. It is intentionally conservative and not uniform in V.

Run: python3 -I -B ward_rooted_haar_fixture.py

The exact fixture checks the radius and Perron-free determinant constants, and independently confirms the linear color-trace cancellation in a small product-graph matrix. It does not numerically form the full N=42 determinant. Still unpaid: actual Hessian remainder on the same chart, high-probability comparison to its tiny ball, regular-flat chart bounds, and off-flat complement. No finite positive coupling or fixed-output B follows from this local density bound alone.
