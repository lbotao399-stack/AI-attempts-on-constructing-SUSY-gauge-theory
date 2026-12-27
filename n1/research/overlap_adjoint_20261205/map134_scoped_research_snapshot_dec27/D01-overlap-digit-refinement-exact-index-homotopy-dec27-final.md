# Exact one-axis digit refinement preserves adjoint overlap index at native cap

Signed 947_breaking_scope Dec27. Finite periodic gauge/AP spin tori, any axis doubling with digit-copy links; actual adjoint shifts with all plaquette commutator norms ε≤1/60. This is an exact gap-preserving Wilson Hermitian homotopy, not an inference from continuum topology. No D01 grade, no claim yet that smooth geodesic refinement preserves cap/action or continuum index.

## 1. Setup and exact Schur homotopy

Fix direction μ. On original Hilbert space let T=T_μ, W=Σ_{i≠μ}(1−(T_i+T_i†)/2), A=Σ_{i≠μ}γ_i(T_i−T_i†)/2, B=W+A. Let P±=(1±γ_μ)/2, C=P−T+P+, D=P−+P+T† and V=DC=CD=P−T+P+T†, E=V†=D†C†. C,D,V unitary. Original Wilson X=B−V, H=ΓX hermitian. On doubled lattice with digital internal bit, T'_μ=[[0,T],[I,0]], T'_i=diag(T_i,T_i). This implements original longitudinal link on one half edge, identity on other, and duplicate transverse links. AP seam lies at original wrap and is included in T. Plaquette norms unchanged maximum. The actual doubled Wilson X'_0=[[B,−C],[−D,B]]. For 0≤u≤1 define
 X_u=[[B,−C],[−D,uB+(1−u)I]].
Γ'=diag(Γ,Γ) makes H_u=Γ'X_u hermitian (ΓC†Γ=D). u=1 is actual digit-copy Wilson; u=0 odd block Γ is invertible and Schur complement in hermitian H_u is Γ(B−CD)=original H. Hermitian congruence therefore gives at u=0 sign trace equal original H (odd Γ has zero trace).

Eliminate y from X_u(x,y)=0, via y=C†B x. Hence kernel iff
 Y_u x=0, Y_u=D†(uB+(1−u)I)C†B−I = uY_1+(1−u)Y_0,
where here Y_1=D†B C† B−I, Y_0=D†C† B−I=E(B−V). I will prove Re⟨Y_0 x,Y_1 x⟩≥.37||x||² even at original cap, implying all convex combinations injective (endpoints already invertible, or positive cross itself suffices). This removes any need to infer index invariance from flattening eigenvectors or continuum sampling.

## 2. Exact native-cap inequalities

For unit x write m=⟨x,W x⟩≥0, q=||Wx||², z=||Ax||². For all distinct axes and inverses ||[T_i^s,T_j^t]||≤ε. Set W_i=(2−T_i−T_i†)/2, S_i=(T_i−T_i†)/2, B_i=W_i+γ_i S_i = I−P_i^-T_i−P_i^+T_i†. Then B_i† B_i=2W_i and ||B x||²≤6m by 3-term Cauchy. Put L=W²−Σ S_i²=2W+Σ_{i<j}{W_i,W_j}. With R_i=1−T_i,
 {W_i,W_j}=R_i† W_j R_i−(T_i†W_j T_i−W_j) ≥−ε I,
so L≥2W−3ε. Distinct i,j each ||[W_i,B_j]||≤ε (spin projectors orthogonal and commute gauge shifts), ||[W_i,S_j]||≤ε, ||[S_i,S_j]||≤ε. Thus ||[W,A]||≤6ε, ||B†B−L||≤9ε, B†B≥2W−12ε, and q+z≥2m−6ε. Further ||[T_i,B]||≤2ε for each perp i because two summands, each ≤ε.

Exact identity Σ R_i† W R_i=2 W²+Δ, Δ=Σ(T_i† W T_i−W), ||Δ||≤6ε. Consequently
 M²=(1/2)Σ||B R_i x||² ≥ 2q−6ε−12ε m,
 M² ≤6q+18ε.
Since ||[R_i,B]||≤2ε, norm triangle on direct sum yields
 ⟨x,B† W B x⟩ = (1/2)Σ||R_i Bx||² ≥ M²−2√6 ε M
 ≥2q−6ε−12ε m−2√6 ε sqrt(6q+18ε).
This remains true when M<√6ε because RHS of first inequality is then negative or trivial.

For gauge-shift unitary C and V the commutators with W are ≤3ε (three perpendicular axes). Let Z=C†B. Thus
 ⟨Zx,W Zx⟩≥2q−6ε−30ε m−2√6 ε sqrt(6q+18ε).

For E=V†, spin anticommutation γ_iγ_μ=−γ_μγ_i gives ||E A−A E†||≤3ε, ||V†A−AV||≤3ε, and ||D† A C†−A||≤3ε. E.g. D†γ_i S_i C†=γ_i(P+ S_i+P− T S_i T†); error ≤ε each. Also D† W C† = E W+error norm≤3ε. Thus D† B C†=E W+A+error norm≤6ε.

## 3. Positive cross form and explicit constant

Expand exactly:
 Re⟨Y_0 x,Y_1 x⟩=⟨Zx,W Zx⟩+1−Re⟨x,Z†D x⟩−Re⟨x,D† B Z x⟩.
Because Z†D=B†V and Re(WV)≤W+1.5ε (identity Re(WV)=W−(I−V)†W(I−V)/2+(V†WV−W)/2), the A term is bounded by 1.5ε via above anticommutation, giving Re⟨x,Z†D x⟩≤m+3ε.
For D† B Z=D† B C† B use (EW+A)B with remainder ≤6ε||Bx||≤6√6 ε sqrt m. Re⟨x,E W² x⟩≤q+3ε sqrt q after commute W to left. Re(E W A) is (EWA−AWE†)/2; expansion E[W,A]+(EA−AE†)W+A[E†,W] shows its form ≤3ε+1.5ε sqrt q+1.5ε sqrt z (the final A acts at bra). Re(AW) ≤3ε, Re(A²)=−z. Therefore
 Re⟨x,D†BZ x⟩≤q−z+6ε+4.5ε sqrt q+1.5ε sqrt z+6√6 ε sqrt m.
Combining,
 c≥1+q+z−m−15ε−30ε m−2√6ε sqrt(6q+18ε)−4.5ε sqrt q−1.5ε sqrt z−6√6ε sqrt m.
Let s=q+z. Use sqrt(a+b)≤sqrt a+sqrt b:
 c≥1−15ε−2√108 ε^(3/2)+s−(1+30ε)m−ε sqrt(16.5²+1.5²) sqrt s−6√6ε sqrt m.
For ε≤1/60, m≤(s+6ε)/2; replacing by worst ε=1/60 gives
 c≥ [1−.25−2√108/(60√60)−.075−(6√6/60)√.05] + .25 s − [sqrt(16.5²+1.5²)/60+(6√6/60)/√2]√s.
The bracket constant is ≥.575, second bracket ≤.450; complete square in sqrt s gives c≥.575−.450²=.3725>.37. This is an explicit finite-cutoff margin, not an asymptotic argument. Hence Y_u injective for 0<u<1, and endpoints invertible (indeed cross >0 already implies both). H_u hermitian invertible continuous. Sign trace stationary, exact equality of overlap indices ν(digit-refined)=ν(original), all noncommuting, AP included. No claim of equivalence for other overlap Wilson masses.

The new proof supplies the actual change in dimension needed for a lattice refinement route. Next separate tasks: inside each one-axis refinement, geodesically change the duplicated intermediate transverse links to midpoints of neighboring slice transports with explicit uniform cap, iterate all axes with curvature contraction and sharp action inflation product, and prove resulting refinement limit allows continuum index theorem. No inference yet of absence of nonzero finite-action zero modes at action <7.5. This note does not treat accidental index-zero pairs, original measure or D01 score.

## Binding independent audit repair and widened cap
Independent 945 cross-check located a directional identity omission: the R_i formula in §2 must use the exact average BOTH orientations R_i^σ=1−T_i^σ. Namely {W_i,W_j}=1/2 Σσ[(R_i^σ)† W_j R_i^σ−(T_i^{−σ} W_j T_i^σ−W_j)], preserves ≥−ε. Similarly 1/2 Σ_{i,σ}(R_i^σ)† W R_i^σ=2W²+Δ with averaged Δ norm≤6ε. Define M²=1/4 Σ_{i,σ}||B R_i^σ x||² and ⟨B†WB⟩=1/4 Σ||R_i^σ Bx||². Commutator direct-sum norm √6 ε unchanged. ALL constants and subsequent conclusions stay exact; do not use unsymmetrized identities. Independent 945 audit confirms §§1,3 exact, conditional ACCEPT with this binding repair.
The same proof allows ε≤.019: put k=(1+30ε)/2, c≥1−15ε−2√108 ε^1.5−6kε−6√6 ε sqrt(3ε)+(1−k)s−[ε sqrt(16.5²+1.5²)+6√3 ε]sqrt s. For ε=.019 this gives constant .50440767, linear .215, root .51224658, and min .19929539> .19. Monotonic worst coefficients as ε increases prove uniform positive gap at this widened cap, permitting intermediate refinement slight increase. The ordinary Wilson square H²≥1−24ε follows from the SAME symmetrized anticommutator lower L=1+Σpairs{W_i,W_j}≥1−6ε plus C_even≤6ε,C_odd≤12ε; safe at widened cap. This cap extension is not a change to original measure, only auxiliary deformation path.
