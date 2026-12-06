# Actual obstruction to uniform raw-link convexity in the strict-subpole collar lift

D06 Issue #300 / PR #303 input fab45c680c94b985e8dbf2d376c1a08dafad8a75, [disjoint_collar_covariance.md](disjoint_collar_covariance.md). Human Renko6626, native Astra astra_measure, independent counterexample reviewer. No Codex. This excludes a specific global/worst-exterior strong Hessian route, not actual mixing or rotational restoration.

## Actual admissible all-mark branch

Use pinned PR53 548321c0d44bf166c895ad11d69bf25978425a54 critical_mass_subpole_signed_chessboard.md (2)–(5): mark native box when lowest INTERNAL W+λ D0*D0 (interior rows) ≤b1/β. At identity all box internal links admit constant spin/color vector (AP signs removed locally by site signs), so internal differences and interior massless Dirac rows vanish; eigenvalue 0 strictly below threshold. Finite-box continuity gives an open all-mark neighborhood of flat full field; with held flat exterior this branch is open in active variables. Native h=c1/(β+λc1), c1/4>b1>b, m≥−b/β in strict-subpole range with m≤0, so μ=m+h satisfies c/β≤μ≤C/β for large β. In this branch H=hI, scalar alarm prefactor constant. Actual all-AP lifted positive conditional law is smooth there, including at identity. The branch is rare, but cannot be excluded by a uniform-all-field or all-exterior coercivity assertion; small neighborhoods of exterior and active configuration have positive lifted measure. No differentiating hard mark across boundaries.

## Exact flat Pfaffian Hessian

Actual effective flat Wilson symbol D_μ(p)=μ+Σ_i w_i+iγ·sin p, w_i=1−cos p_i; singular square μ²+2(1+μ)Σw_i+2Σ_{i<j}w_iw_j ≥c(μ+|p|)² on first Brillouin chart, uniform for small μ. Derivatives of inverse satisfy ||∂^α D_μ^-1||≤Cα(μ+|p|)^(-1-|α|) by differentiating inverse. Smooth dyadic annuli of radius ρ≥μ plus inner μ ball (high momenta smooth periodic) yield Fourier coefficient C_J ρ³(1+ρ|z|)^-J by integration by parts. Sum over annuli split at ρ≈1/|z| (for |z|≥μ^-1 all tails), obtaining
||G∞(z)||≤C_J(1+|z|)^-3(1+μ|z|)^-(J−3)
for J>4, take J=10. The finite all-AP Fourier grid kernel equals signed periodization Σ_{k∈Z⁴}(−1)^{Σk_i}G∞(z+kN) by absolute convergence. For shortest lifts z, k≠0 images length ≥N|k|∞/2, total ≤C μ^{3−J}N^-J, bounded by same decay expression at d≤CN when N≫β. Uniform site- and block-distance bound.

For same color angle θ on direction-2 links, K(z)=∂_{θ_{0,2}}∂_{θ_{z,2}} log Pf(CD_μ)|0, on actual constant-mark branch. Translated AP seam signs cancel in closed traces, K real and even. Jacobi gives ½Tr(GD''−GD'_e GD'_f), D''=0 e≠f. Link derivatives rank fixed, bounded norm, actual endpoints. Hence away from neighboring links ||K(z)|| ≤C(1+d)^-6(1+μd)^-(2J−6), bounded O(1) near. With 4D shells and shortest lifts, Σ_z |z|_1²|K(z)|≤C(1+logβ).

Constant Fourier coefficient k0=Σ_z K(z) is NOT set zero at finite N. Vary every dir2 link by same Abelian color angle θ, all-mark branch retained (flat commuting holonomy). Adjoint charges ℓ=0,±2 in quaternion angle convention shift p2+ℓθ. Per-volume log Pf second derivative k0=(1/2)Σ_ℓ ℓ² N^-4Σ_{p∈AP4} f_μ(p), f_μ=tr[D^-1∂₂²D−D^-1∂₂D D^-1∂₂D]=∂₂ tr(D^-1∂₂D). Periodic integral zero. Analytic strip |Im p|∞≤cμ via finite trigonometric perturbation O(|Im p|) and real inverse norm≤1/μ. f_μ holomorphic with norm≤Cμ^-2 there; no global log branch required. Shift contour on Fourier coefficients: |fhat(n)|≤Cμ^-2e^-cμ|n|_1. All-AP grid alias only n∈NZ⁴, factors (−1)^{Σ n_i/N}, zero mode zero. Thus |k0|≤Cβ²e^-cN/β, actual finite toron alias paid.

Exact Pf Hessian quadratic for any real scalar X_x dir2:
Σ_{xy} X_x K(y−x) X_y = k0||X||²−½Σ_z K(z)||τ_z X−X||².
Shortest lattice telescoping ||τ_zX−X||≤|z|_1||∇X||. Consequently |L''(X)|≤C[β²e^-cN/β||X||²+(1+logβ)||∇X||²]. Scaled angle θ=X/√β divides by β. Wilson at flat exact scaled Hessian Σplaquette(dX)^2≤C||∇X||². Alarm prefactor has zero differential on branch.

## Physical cheap direction with fixed exterior, gauge fixing

Active cube A_x(R) (R≫L as in prior collar), exterior links identity. Boundary vertices held gauge identity. Use rooted forest attaching each interior vertex to one boundary root (no paths joining distinct fixed roots); fix these tree links to I by triangular Haar changes, remaining link Haar factors exact. Choose ψ_x=Π_{j=1}^4 f((x_j−x0_j)/r), f(t)=(1−t²)^3_+, r=⌊R/4⌋. Let Y1=D2^-ψ, Y2=−D1^-ψ, others zero. Commuting backward differences imply divergence D^-·Y=0, ||Y1||=||Y2||. X only dir2=Y2, supported away from boundary. ||X||²≥cr² by derivative-nonzero interval times r⁴ points with |Y2|≥c/r; ||∇X||²≤C by C² bounded second differences O(r^-2). Ratio ≤C/R². Exact rooted tree gauge curve tangent X^F=X+dφ, φ=0 on boundary/exterior, kills forest links. Divergence-free pairing gives <Y,X^F>=||X||², hence ||X^F||≥||X||/√2. Thus nonzero physical direction, not a global toron or gauge direction.

Wilson and lifted Pf Hessians unchanged by gauge transform at flat stationary configuration (first derivatives zero, Pf by global color conjugation, so coordinate second derivative of path does not contribute). Product remaining-link Haar exponential-angle Jacobian J(r)=(sin r/r)^2 gives scaled negative log Hessian 2/(3β) per unit coordinate. Combining all terms, actual scaled negative-log conditional density Hessian at identity satisfies a Rayleigh quotient upper bound in this fixed retained-link forest/Haar metric
```
λ_min ≤ C [ β^-1 + R^-2 (1+(1+logβ)/β) + β e^-cN/β ].     (H4)
```
For R=C_pβ² on logarithmic calendar all terms tend zero. A periodic-global variant with zero-mean transverse X_x=cos(2πx1/N) would give R replaced by N; collar version is stronger relevant to held exteriors, not just torons. This does NOT claim negative curvature, gauge-noninvariant coordinates or arbitrary coordinate-invariant spectral lower bounds.

## Consequence and next viable avenues

Owner PR268 inspected at 6affea2feb735d7378c09088ecc6e12b45ce4beb, rg/CLEAN_FIXED_SECTOR_COVARIANCE_CRITERION.md requires uniform H''≥κI with scaled product cube metric and weighted-row slack, exact chart and no exterior recombination. H4 rules out imposing fixed κ>0 on ALL original tagged lifted configurations/exteriors in the raw-link or specified forest exponential coordinate metric, even with flat fixed exterior. Does not refute owner criterion conditional on a genuinely clean sector; all-mark branch is rare. Discarding rare sectors with actual marked error, curvature-relative Hessian/Hodge norms, nonlocal spectral treatment or multiscale gluing may evade. The unconditional annular covariance on actual same tagged lift remains genuinely open. No tuned trajectory, full D06, or score claim.

