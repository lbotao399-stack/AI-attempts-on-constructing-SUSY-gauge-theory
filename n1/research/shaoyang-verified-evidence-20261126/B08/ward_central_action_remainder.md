# Actual mixed central Wilson action: explicit finite error after g-scaling

**Scope.** Fixed N=42, original compact Wilson gauge action in the same rooted cone as [PR81 Wilson central proof, pinned head 43e9be57](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/README.md#L27-L57) and [original action convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L26-L35). This supplies the previously unpriced **nonconstant action** Taylor term. Mass plays no role in the gauge estimate, so the bound holds uniformly for the entire original |m|≤1/2592. It does not price Haar, the source product, the cone domain replacement or the signed finite-g Ward margin.

Let A denote the constant four link Lie rows and Y the actual mean-zero transverse generator array, in T_i=−i sigma_i/2 units, and use the finite normal model

$$
 E_0(A,Y;g)=\tfrac V2 P+\tfrac12\langle y,H_0y\rangle,\qquad
 a_i=r u_i n+(g/r)v_i,\quad q=g/r^2,\quad Y=g y.
$$

Here P is the exact constant-cone quadratic form from ward_actual_central_constants.md; its eigenvalues per perpendicular color lie in [1,4] as a form in v. H_0 is the actual Wilson action Hessian at identity on the original transverse mean-zero link space. Its symbol is the nonzero lattice Laplacian there, since the normalized fundamental Wilson term equals the sum of squared Frobenius plaquette distances and a Lie vector's Frobenius norm is 1/sqrt(2) of its coefficient norm. Thus H_0≥(4/441) I at N=42. All central seam signs are invisible to the plaquettes.

## Explicit global link-log differential bound

For a skew-Hermitian fundamental exponential exp(B), its m-fold Fréchet derivative in skew directions V_i obeys ||D^m exp(B)[V_1,…,V_m]||≤∏||V_i||. The standard ordered-simplex formula has m! orders each of volume 1/m!, and all interleaved exponentials are unitary. In generator units ||V_i||=|v_i|/2, and reversing a link replaces B by −B with the same bound. Applying the four-factor product rule to the physical plaquette action 4−2 Re tr_f U_p gives, for a plaquette-relative link sum l_p(Z)=Σ_(e in p)|Z_e|,

$$
 |D^3S_p(B)[\Delta,Y,Y]|
 \le \tfrac12\,l_p(\Delta)\,l_p(Y)^2.
$$

This bound allows the same Y direction to hit a matrix multiple times. The trace times two costs four in the operator norm, and three Lie generator insertions cost 1/8. Summing the estimate uses l_p(Delta)≤4||Delta||_infty and Σ_p l_p(Y)^2≤24||Y||² (each link belongs to six plaquettes), yielding

$$
 |D^3 S_W(B)[\Delta,Y,Y]|\le48\|\Delta\|_\infty\|Y\|^2.
$$

This holds on every real log-link array B before selecting the chart: no inverse, mass hypothesis, or small-field approximation enters the differential bound itself.

Translation invariance at every constant A makes the link derivative constant by lattice direction. Because Y has zero site mean separately in each direction, D S_W(A)[Y]=0 exactly. Taylor's integral formula in Y, and the Hessian difference integrated on the straight log-coordinate segment from zero to A+tY, therefore give

$$
 \left|S_W(A,Y)-S_W(A,0)-\tfrac12\langle Y,H_0Y\rangle\right|
 \le (24\|A\|_\infty+8\|Y\|_\infty)\|Y\|^2 .
$$

The 24 and 8 are respectively 48∫(1−t)dt and 48∫t(1−t)dt. This changes none of the actual rooted coordinates or the complete action.

## Named central cone and scaled envelope

Take R_c=10^(-11), r_*=R_c/4, sqrt(g)≤r≤r_* with 0<g≤r_*², valid longest-row coordinates, and ||Y||_infty≤R_c/4. Then actual combined link array max|A+Y|≤R_c/2 lies in the proved original central chart. Combine the previous exact compact constant-action estimate with the new transverse term:

$$
 |S_W(A,Y)/g^2-E_0|
 \le \frac V3r^2\|v\|^2 +\frac V6q^2\|v\|^4
       +(24r+8g\|y\|_\infty)\|y\|^2.
$$

The stronger **lower** comparison is

$$
 S_W(A,Y)/g^2\ge \lambda E_0,\qquad
 \lambda=1-1764R_c.
$$

Indeed the constant energy is bounded below by (1−r²/6)(V/2)P; the transverse relative error is at most (24r+8||Y||_infty)/(2/441) ≤ 1764R_c. This gives actual Gaussian domination of the joint normal directions, not just a formal fixed-background Hessian.

### An explicit absolute unlogged Gaussian price for the action alone

For each fixed u and axis n, compare the exponential of S_W/g² with exp(−E_0) on that actual named cone subset, then integrate its absolute majorant over all v,y; no restriction was imposed on the y Gaussian for this upper estimate. Write d=9(V−1), h=lambda·4/441 and b=5292≥sqrt(d+2) at N42. The ratio of normal Gaussian masses at lambda E_0 and E_0 is lambda^(-(d+6)/2)<4/3, since Bernoulli at the ceiling integer gives 1−ceil((d+6)/2)(1−lambda)>3/4. Under the normalized Gaussian for lambda E_0,

- E||v||²≤6/(lambda V), E||v||⁴≤48/(lambda² V²);
- E||y||²≤d/h, E||y||³≤d b/h², using Cauchy–Schwarz of its second/fourth moments and h<1.

Now use |exp(−s)−exp(−t)|≤|s−t|exp(−min(s,t)). The radial integral dr/r of its power factors has r² integral <r_*²/2, q² integral <1/4, r integral <r_*, and g integral ≤r_*²/(2e)<r_*²/4 (maximize x log(1/x) with x=g/r_*²). Dividing the resulting absolute **unlogged** integrated action difference by the full same-u Gaussian mass at E_0 gives the exact rational bound

$$
 \frac43\left[
   r_*^2/\lambda+2/(\lambda^2 V)+24r_*d/h
   +2r_*^2 d b/h^2
 \right]<1/4 .
$$

The radial log factor of the leading contribution is not included in this 1/4. Nor does it control removing the actual cone's normal-variable cutoffs, multiplication by rapidly varying sources, or compensation of any signed estimator. It addresses just the action replacement now with concrete constants under the specified original regulator.

## Exact mechanism obstructing a purely quadratic-in-r mixed error

The linear r factor of the mixed bound should not be discarded by analogy to the compact constant-action sinc. Take an actual constant Cartan flat link A_1=a T_3 in direction 1 and identity in the other directions, and choose an ordinary mean-zero divergence-free transverse charged variation Y_2(x) proportional to cos(k x_1) T_1+sin(k x_1) T_2, k=2pi/N, with all other Y directions zero. The real sine/cosine pair is one physical two-color mode. Its covariant shifted curvature symbol has squared length 4 sin²((k+a)/2) (choose the covariant charge phase convention accordingly), different from 4 sin²(k/2). The derivative at a=0 is 2 sin k≠0. The coefficient of a in the action Hessian, on these unaltered Y coordinates, is therefore generally nonzero. This does not establish that the resulting *signed integrated* linear term is nonzero after symmetry averaging; it prevents a pointwise O(r²) mixed replacement without a changed normal model or a cancellation proof.

Run: python3 -I -B ward_central_action_fixture.py

The exact fixture checks the dimensional constants, per-plaquette derivative factors, the scaled reserve, and the strict rational Gaussian price. Neither the fixed-output coupling nor a finite-g Ward sign enclosure is claimed.
