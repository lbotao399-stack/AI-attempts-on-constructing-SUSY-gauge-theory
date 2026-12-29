# Actual scalar-mass double contact: local quadratic curvature bound on admitted Wilson fields
Signed /root/u10_sector. Exact raw local mass double contact aba1a5478186a7b13a5e0513e0c24b68d14f7b07dc00a3ad0a4d0ad55c3fff96; actual spectral gap and finite-hop resolvent local trace source b1313f47…/922f4c4e… previously independently accepted. Deterministic finite-volume bound only, no renormalized continuum gain or local pressure claim.

## 1 Exact sign density and actual profile placement
Write S=sign H on actual admitted microscopic Wilson H, Γ chirality. D=(1+ΓS)/2. From [F,Γ]=0 and S²=1, literal K_f=(1−2D)Γ[F,D]=−½ Γ S[F,S]=½Γ(F−S F S). Hence actual raw double cross scalar from aba1 is
   −½Tr(G K_f)=¼∑_{x,y} g(x)(f(y)−f(x)) T_U(x,y),
   T_U(x,y)=tr_spin,color Γ S_U(x,y) S_U(y,x).
Here ∑_y T_U(x,y)=tr Γ=0 at each x, S selfadjoint gives T real. No claim T antisymmetric or col cancellation. This is complete same actual local contact, not the full current or covariance. For smooth physical f, its exact endpoint difference has |f(y)−f(x)|≤a ||∇f|| d(x,y) on periodic mesh. At flat U=1 each T_0(x,y)=0 by Γ times ≤2 gamma as aba1 (S=Γ spin scalar+vector). Below bound quadratic in actual local curvature without assuming all actual random links weak.

## 2 Finite endpoint resolvent expansion in actual axial gauge
Fix root x. Choose actual site rotations by transport along deterministic rooted coordinate paths on the shortest lift to each site; conjugate H_U and S_U accordingly, T_U unchanged because color rotations commute Γ. Keep actual AP deck phases in H0 and HU; at nearest-neighbor e away from winding seam, ΔH=HU−H0 is exactly the finite Wilson hop multiplied by aligned adjoint A_e−1, including reverse and both endpoint signs. Let d_e=||A_e−1||≤2. Since A_e is real orthogonal,
   A_e−1 = B_e+C_e, B_e=(A_e−A_eᵀ)/2, C_e=(A_e+A_eᵀ)/2−1=−½(A_e−1)ᵀ(A_e−1).
B_e is real skew/color trace zero, C_e norm ≤d_e²/2. Each reverse hop has corresponding skew/quad pieces; actual AP seam does not alter trace. This is an exact split, not a small-link Taylor hypothesis or a new field profile.

Use the ordinary sign integral S(H)=π⁻¹∫_R (H−it)⁻¹ dt in symmetric improper sense (equivalently H(H²+t²)⁻¹). For differences the integral absolutely convergent. Write R0=(H0−it)⁻¹, RU=(HU−it)⁻¹. Exact endpoint resolvent formula
   RU−R0=−R0 ΔH R0+R0 ΔH R0 ΔH RU.
H0 and actual HU have common admitted gap λ>0 in H². For fixed small Combes–Thomas rate κ, both resolvent weighted row/col kernels ≤C(λ+t²)^−1/2, by conjugation finite hops and a spare smaller rate (same previous actual rank resolvent proof, direct Hermitian H−it gap). No interpolation between endpoints. S_0,S_U weighted row/col bounded by original actual sign integral H(H²+t²)^−1. Consequently exact S_U=S0+S_lin+S_rem, where S_lin=−π⁻¹∫R0 ΔH_B R0 and S_rem includes same linear map of ΔH_C plus exact second-order term. S_lin carries one actual skew color B_e with flat surrounding spin kernels proportional to color identity. S_rem carries one d_e² factor or d_e d_{e'} at two true links; all weighted paths retain resolvent kernels, and integrals ∫(λ+t²)^−1 and ∫(λ+t²)^−3/2 finite. Similarly S_U−S0 has bound linear in actual d via exact −R0 ΔH RU.

Expand actual T_U−T0 using
   S_U(x,y)S_U(y,x)−S0(x,y)S0(y,x)
 = (S_U−S0)(x,y) S0(y,x)+S0(x,y)(S_U−S0)(y,x)
    +(S_U−S0)(x,y)(S_U−S0)(y,x).
The trace of either S_lin × S0 term is ZERO: each term has one skew B_e with no other nontrivial color matrix. No gamma assumption in this first-order trace. All other terms have actual two d factors or one d². Use d_e d_{e'}≤(d_e²+d_{e'}²)/2 before sums; retain a small part of loop-length decay to pay e distance from x and y distance from x, then sum all other actual path/endpoint indices by weighted row/col norms. Fixed spin/color dimensions. Thus with constants independent of period,
   |T_U(x,y)|≤C e^{-κ' d(x,y)} ∑_e e^{-κ' d(x,e)} d_e²,
possibly reduce κ'>0. Explanation of no extra global factor: each closed two-end row chain visits x,y and all struck e; after retaining decay of these distances, pin x, struck e, and y, bound intermediate sums by product of remaining weighted row/col norms (d_e from finite hop C and endpoints). For the double difference two resolvent integrals independent auxiliary variables, both absolutely integrable, not two physical random laws. This argument includes large d_e and never requires analytic extension of an off-cap curve.

## 3 Actual local curvature in the chosen rooted paths
Use deterministic ordered-coordinate root paths on shortest torus lifts. For e at d(x,e)<n/4, n the period in sites, paths root→o_e→end_e versus root→end_e both in common contractible lift and differ by at most C(1+d(x,e))² elementary swaps of directed steps (path lengths ≤C(1+d), coordinate ordering). Each swap is actual plaquette, all within C(1+d) of x; unitary telescoping yields d_e≤∑_p m_{e,p} ||Ad U_p−1|| with total incidence ≤C(1+d)^2. By Cauchy, d_e² ≤C(1+d)^2∑_p m_{e,p} ||Ad U_p−1||². This is a finite actual path comparison, not changing link field. Hence summing e with e^{-κ' d(x,e)} and true shell counts O((1+r)^4), absorb polynomial into spare rate, sum incidences ≤C(1+d)^4 and rearrange by p. Bound ≤C∑_p e^{-κ'' d(x,p)} r(p)², where r(p) fundamental deviation and adjoint norm ≤C r(p). Links outside near-root region (including shortest-path seam; choose fixed smaller radius n/C if needed to ensure path hull common lift) d_e≤2 and total tail ≤C e^{-κ'' n}. No claim their holonomies determined by curvature. Therefore
   |T_U(x,y)|≤ C e^{-κ'' d(x,y)} [∑_p e^{-κ'' d(x,p)} r(p)² + e^{-κ'' n}].
This is a quadratic CURVATURE bound on actual admitted endpoints (microscopic cap ensures gap) and finite torus winding, no full random rare or gauge-temperature estimate. AP signs retained and cancel only as color-scalar factors, n fixed physical period would grow in microscopic sites.

Combining exact §1 gives paired local scalar contact bound
 |−½Tr(GK_f)| ≤ C a ||∇f||∞ ∑_x |g(x)|[∑_p e^{-κ''d(x,p)}r(p)²+e^{-κ''n}],
with fixed one extra polynomial d moment absorbed. This is actual double cross mass-bilinear contact at a common raw overlap read with no pointwise Pf division. It is NOT a proof of the renormalized scalar contact vanishing: physical lattice root count, actual wave/field factors, compensated source and nonlinear local numerical subtraction must still be controlled; absolute curvature price can remain UV extensive. No high-order gauge scalar extension, no U12 grade.
