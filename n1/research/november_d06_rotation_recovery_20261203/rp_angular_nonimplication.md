# A reflection-positive negative control for the annular angular inference

D06 Issue #300 / PR #303 input fab45c680c94b985e8dbf2d376c1a08dafad8a75. Human Renko6626, native Astra fresh_scope_audit, independent proof_audit. No Codex. Auxiliary counterexample only: it disproves the inference from local conditioning, site convergence, hypercubic symmetry, positive covariance, and reflection positivity to the physical angular estimate; it is NOT a Wilson–Majorana counterexample.

## Actual H3 Fourier target

On the original tagged lift, translation invariant K_N(h)=Cov(q_0,q_h) is bounded uniformly by native B2. For smooth compact guarded F periodized in lifted charts of fixed P, define exact sampled anchor f_a(z)=a⁴Σ_x F(ax,ax+z), continuum f(z)=∫_P F(X,X+z)dX, smooth periodic in z. Then
a²Σ_{x,y}F(ax,ay)K_N(y−x)=a^-2Σ_h f_a(ah) K_N(h).
With unnormalized Khat_N(k)=Σ_h e^{-2πik·h/N}K_N(h), exact Fourier sum is a^-2Σ_{k∈Z⁴} fhat_a(k)Khat_N(−k mod N) (K even removes sign). Smooth uniform anchor cubature of arbitrarily high order p costs O(a^p)*a^-2Σ|K|=O(a^{p−6}), so replacing by f is valid only paying p>6 and easily superalgebraic. Let f_Q(z)=f(Q^-1 z) on common guarded lifted chart, extended periodically. In difference Δf=f_Q−f, integral/zero Fourier coefficient, Δf(0) and the Laplacian of Δf at zero vanish by SO4 invariance; hence constant and isotropic |k|² contact terms in all-mode Fourier sum cancel. A sufficient actual low-mode theorem would find polynomially bounded A_N,B_N so for some fixed δ>0,
sup_{|k|≤N^δ}|Khat_N(k)−A_N−B_N |k|²|=o(a²)
(or a corresponding weighted summed residual with polynomial k growth paid by test smoothness). High modes paid by |Khat|≤CN⁴ and smooth Fourier tail, including polynomial fitted coefficients. This is sufficient, not necessary; it allows local scalar contact divergence rather than demands absolute covariance decay. Existing PR268 endpoint_pressure_curvature_coefficient (fixed positive bare mass global mass-integrated pressure) and NEAR_POLE_CONNECTED_SCALAR_DENSITY_CONCENTRATION (compact-band density concentration) do not pay this physical low-mode angular residual on strict subpole. No such actual bound proved here.

## Auxiliary finite-range Gaussian with all-axis RP

On even N⁴ periodic torus let L_μ positive nearest-neighbor one-dimensional Laplacian in coordinate μ, m0>0 fixed, and centered real Gaussian X with positive precision
Q_N=N^-4 Π_{μ=1}^4 (m0²+N²L_μ).
This product of commuting positive matrices has graph range≤4. Disjoint active patches with separation>4 have zero off-diagonal precision block; conditioned on the full underlying exterior X (not on the non-injective transformed q below), conditional laws factor exactly and conditional means depend solely on range-four boundary shell. This satisfies a stronger analogue of Q1/Q2 and annular mean locality. No tag needed. Translation and proper hypercubic invariant. Covariance
C_N(h)=Π_μ G_N(h_μ), G_N(s)=Σ_{k∈Z_N} e^{2πiks/N}/(m0²+4N²sin²(πk/N)),
because N⁴ in the inverse cancels tensor Fourier normalization.

For each axis reflect across bond midplane t=1/2 with positive half t=1,...,N/2. One-dimensional massive periodic Green recurrence gives
G_N(t+s−1)=c_N[e^{-κ(t+s−1)}+e^{-κ(N−t−s+1)}],
κ>0, 2coshκ=2+m0²/N², c_N>0. This reflected cross is sum of two positive rank-one matrices on half. Tensor with positive transverse covariance is PSD. Finite Gaussian reflection positivity follows: for character functions e^{iv·X_+} the reflected Gram entries factor positive one-vector normalizations and exp(v^T C_cross w), PSD by exponential power series of Gram products. Such characters span a dense subset of finite Gaussian L²; pass by Cauchy–Schwarz. Applies along every axis. Let q_x=s0+ε_N sin X_x, ε_N=β^-M for fixed M>0 and logarithmic β. q bounded and E|q−s0|≤ε_N, inherits all-axis RP by pullback; covariance positive type. Conditional independence and collar inferences refer to complete underlying X, not q-only Markov property.

## Macroscopic angular failure

Centered k reps |k|≤N/2 give N² sin²(πk/N)≥4k², so dominated convergence of summable k^-2 Fourier tails gives uniform convergence at lattice samples to continuous periodic
G(u)=Σ_{k∈Z}e^{2πiku}/(m0²+4π²k²)=cosh(m0(1/2−|u|))/(2m0 sinh(m0/2)),
|u|≤1/2. g=G(0)>0, G'(0+)=-1/2. v_N=C_N(0)→g⁴. Exact Gaussian characteristic identity gives Cov(q_x,q_y)=ε_N² e^-v_N sinh C_N(h). In fixed physical period P, small s=r/P>0, compare axis displacement re1 to proper rational rotation r(3e1+4e2)/5. Limit C_axis=g³G(s), C_rot=g²G(3s/5)G(4s/5). Thus C_axis−C_rot=g³ s/5+O(s²)>0, and sinh is strictly increasing. Choose nonnegative smooth compact separated bump F about (0,re1) small enough that strict difference holds throughout support and rotation remains within guard. Riemann sums and uniform convergence, then rotating variables in the integral, give nonzero constant c_F for a⁸Σ_{x,y}F(ax,ay) weighted covariance difference divided by ε² (compare rotated test F_Q, not nonlattice evaluation). Entire support has dist∞>8R eventually for R=O(β²). Therefore physical angular defect = a^-6 ε_N²(c_F+o(1)), diverges despite exact finite-range conditioning, all-axis RP, hypercubic symmetry, bounded local score and B1 site concentration. The actual K_N low-frequency control above cannot follow from those properties alone.

This is a scalar auxiliary lattice law, not the original positive tagged lift. Its precision grows on the order N⁴ and its finite-P limit has an explicitly anisotropic nonrelativistic covariance. No inference that actual Wilson parameters or the D06 physical whole-space theorem fail. Actual quantitative gauge-sector mixing or special angular structure must enter.

