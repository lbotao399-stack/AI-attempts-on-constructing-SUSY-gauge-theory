# Actual finite-action overlap index: exact relative sign trace, quadratic curvature, and explicit coarse action bound

A real lattice index-action source, but its explicit constants are NOT sharp enough to exclude protected subthreshold cores. No geometric continuum index equality assumed. Original native admission pinned by parent: XuGap/ActualU1GaugeAdmissionU01.lean theorem actual_plaquette_admitted, gaugeDensity≠0 ⇒ fundamental Mat2 ℓ2 op chord ||I−U_p||<1/120; ActualFiniteSU2OverlapU01.lean actual Wilson E_p=1−(1/2)Re tr₂U_p=(1/2)||I−U_p||², plaquetteWeight exp(β/2 Re tr₂u) collar(u). Adjoint op chord ≤2 fundamental ≤1/60 (closed bound in raw limits). SHA sources in parent checkpoint. Use literal original normalization.

## 1. Relative chiral index on Hdot1 equals ell2 trace for finite defect

Let actual finite-action dislocation in genuine ell4 gauge; first suppose literal finite defect (links identity outside finite S). Actual h=ΓX selfadjoint, H=h²=X†X, chiral involution hatΓ=Γ(I−2D)=−sign h. Set P=(I+hatΓ)/2 and free P0. Actual P−P0 is doubly exponentially anchored to S by exact gapped sign/polar endpoint difference, hence trace class on ell2 and maps Hdot1→ell2 (Hdot1 embeds ell4) as well as ell2→Hdot1. Actual Hdot1 chiral Fredholm index from accepted B7 note equals index(P0 P:ran P→ran P0) on Hdot1 since actual D differs compactly from free D0 P0 there.

This is same relative pair index on ell2 despite Hdot1 projections not orthogonal. Kernel vectors satisfy x=Px and P0x=0, hence x=(P−P0)x∈ell2, and converse ell2⊂Hdot1. For cokernel, any y∈ran P0(Hdot1) has y−P0P y=P0(P0−P)y∈ell2 (P0 bounded ell2), so its quotient class represented in ran P0(ell2). If y in ell2 equals P0x for x∈ran P(Hdot1), then x−y=(P−P0)x∈ell2 ⇒x∈ell2, proving quotient injection too. Thus both cokernel and kernel dimensions coincide. Orthogonal trace-class pair formula on ell2 gives
ind_chiral = Tr(P−P0) = −(1/2)Tr(sign h−sign h0).
Original actual chiral index is n_+−n_−. Sign convention irrelevant for absolute bound.

For general actual finite-action ell4 gauge, truncate weak tail to literal finite defect by actual small-link radial log scaling outside large radius (as accepted actual Fredholm index stable). All modified plaquettes lie where true links uniformly→I, hence preserve original collar/gap. Index unchanged. Need also action convergence of truncation: abrupt cutoff at radius R does NOT automatically preserve finite action small tail (boundary link energy could sum R³ sup²). Use smooth radial cutoff on annulus of width R and small actual log tails; discrete derivative estimate yields added curvature squared sum bounded by C R^-2 Σ_annulus |a|² + C Σ_annulus |a|⁴, which tends0 by ell4 tail and annulus volume O(R⁴), plus original tail action. Detailed proof in §5. Thus finite-defect action arbitrarily close to actual action, so any uniform bound below transfers to general finite-action dislocation.

## 2. Exact spin-grade cancellation

Write X=W−1+Q, W=Σ Wμ, ∇μ=(Tμ−Tμ†)/2, Q=Σγμ∇μ. Then
H=L+C,  L=(W−1)^2−Σ ∇μ² = I+Σ_{μ<ν}{Wμ,Wν},
C=C1+C2, C1=[W,Q]=Σν γν Σ_{μ≠ν}[Wμ,∇ν],
C2=−Σ_{μ<ν}γμγν[∇μ,∇ν].
L is actual spin scalar; C1 grade1 and C2 grade2, both Hermitian contributions. Free H0=L0, C0=0. Actual finite defect L−L0 and C finite supported. With R_L=(L+t)^−1,R_H=(H+t)^−1, exact resolvent expansion
R_H=R_L−R_L C R_L+R_L C R_L C R_H.
In the relative sign trace integral sign h=(1/π)∫_0∞ t^-1/2 hR_H dt, first term Tr(hR_L−h0R_L0) vanishes exactly by spin trace Γ times grade0/1 (difference trace class). Second Tr(hR_L C R_L) vanishes exactly by spin trace Γ times grade≤3. Remaining exact
ind_chiral=−(1/(2π))∫_0∞ t^-1/2 Tr[h R_L C R_L C R_H] dt.
Since h commutes R_H, rotate cyclically to Tr[h R_H R_L C R_L C]. All terms trace class for literal finite defect, and absolute t-integrability follows from the bounds below (or endpoint sign difference trace bound). This is actual quadratic curvature expression, not continuum approximation.

## 3. Explicit original-cap positive L lower and HS curvature normalization

Let δ_ad=max adjoint op plaquette chord≤1/60. Actual cross shift commutators [Tμ^±,Tν^±] norm≤δ_ad exactly. Since Wμ=δμ†δμ/2, δμ=I−Tμ, for μ≠ν
{Wμ,Wν}=δν† Wμ δν + (1/2)[Wμ,δν†]δν + (1/2)δν†[δν,Wμ].
First term positive, remaining norm≤2 δ_ad because ||[Wμ,δν†]||≤δ_ad and ||δν||≤2. Thus L≥(1−12δ_ad)I≥.8 I. Also ||C||≤(12+6)δ_ad≤.3 since each [Wμ,∇ν] and [∇μ,∇ν] norm≤δ_ad by averaging four true unitary commutators. Hence H≥.5 I (independently actual original gap).

For actual SU2 plaquette cosθ+i sinθ n·σ, adjoint rotation angle2θ yields color HS chord²=8 sin²θ≤16 E_p. Each [∇μ,∇ν] has four distinct coordinate shifts ±μ±ν, each coefficient ±1/4 times true transported plaquette chord; each elementary μν face occurs four oriented corners, so color-coordinate HS²≤4 Σ_{p plane} E_p. Same bound for [Wμ,∇ν]. For C1, at each spin γν distinct μ coordinate shifts disjoint, hence summing HS squares exactly; spin trace orthogonality factor4, directed plane count two gives ||C1||HS²≤32 A. For C2, spin γμγν orthogonal factor4, unordered plane count one gives ||C2||HS²≤16 A. Cross grades orthogonal. Thus actual ||C||HS²≤48 A, A=total original Wilson action.

## 4. Explicit coarse action inequality and numerical insufficiency

By cyclic quadratic trace and HS Cauchy,
|ind_chiral| ≤ ||C||HS²/(2π) ∫_0∞ t^-1/2 ||hR_H|| ||R_L||² dt
≤48 A /(2π sqrt(.5)) ∫_0∞ t^-1/2 (.8+t)^−2 dt
= [12/(sqrt(.5) (.8)^(3/2))] A <24 A.
We used ||hR_H||=sup sqrt(λ)/(λ+t)≤1/sqrt(.5); sharper t dependence improves coarse constant little. Thus any actual nonzero index (Kramers ensures |ind|≥2) requires A≥1/12, in this normalization. This is a genuine uniform explicit positive bound but far below the physical required Acrit=32π²/45; it cannot remove protected multicore mixing. The desired coefficient to exclude any nonzero Kramers index at A<8π²/9 would be ≤2/(8π²/9)≈.228, versus current24 (or ≤.456 if actual index multiple4 proved, not assumed). A sharp route needs momentum-resolved spin-grade quadratic cancellation and explicit fixed-cap remainder, or a different topological bound. Numerical free scalar resolvent averages alone do not prove it. No sharp threshold claimed.

## 5. Smooth tail truncation action convergence (actual ell4 gauge)

In genuine global ell4 link gauge write exterior U_e=exp a_e with small principal antiHerm log, a∈ell4 on tail. Let χ_R at link midpoints equal1 inside R and0 outside2R, Lipschitz C/R. Define U^R_e=exp(χ_R(e) a_e) on exterior annulus/tail; exact original interior unchanged. For each modified plaquette p, all four logs small. Uniform finite-dimensional BCH/product expansion gives log U_p = da(p)+O(Σ_{e⊂p}|a_e|²) (literal signed edge linear curl), and similarly log U^R_p=d(χ_R a)(p)+O(Σ|a_e|²). Fix χ value χ_p at one corner/midpoint; d(χ a)=χ_p da+O(R^-1 Σ|a_e|) on annulus. Therefore
||log U_p^R|| ≤ C ||log U_p|| + C Σ_{e⊂p}|a_e|² + C R^-1 Σ|a_e|
on modified annulus, and U_p^R flat outside enlarged 2R buffer. Since small logs chord comparable, squared sum over annulus ≤C action_tail + C Σ_tail |a|⁴ + C R^-2 Σ_annulus |a|². Last term ≤C (Σ_tail|a|⁴)^1/2 by O(R⁴) raw volume and Cauchy. All tend0. Interior unchanged, outside flat, so total A(U^R)→A(U). The actual log interpolation between U and U^R (multiply tail logs by 1-s+sχ_R) preserves collar for all sufficiently large R because max individual exterior link deviations→0; ℓ4 continuous. Thus exact Fredholm index unchanged, and above uniform coarse bound passes to actual finite-action field. This does NOT prove any continuum geometric index equality or sharpen constants.

## 6. Sharper exact Wilson scalar form lower and chiral square-root identity (candidate toward variational bound)

The crude L≥.8 used above can be refined at the quadratic form level without large weighted kernel constants. With δμ=I−Tμ, Wμ=δμ†δμ/2, exact
<ψ,{Wμ,Wν}ψ> = (1/2)||δμδνψ||² + Re<ψ,[Wμ,δν†]δνψ>.
Expand [Wμ,δν†]=(1/2)δμ†[δμ,δν†]+(1/2)[δμ†,δν†]δμ. First term bounded below by −(δ_ad/2)||δμψ||||δνψ||≥−δ_ad(Eμ+Eν)/4. Second term bounded below by −(1/2)||[δμ†,δν†]†ψ|| ||δμδνψ||. Combine positive second-difference square using completion:
(1/2)X²−(1/2)YX≥−Y²/8.
Therefore exact
<ψ,(L−I)ψ> ≥ −(3 δ_ad/4) E(ψ) −(1/8) Σ_{μ<ν} ||[δμ†,δν†]†ψ||².
The last is literal local curvature-squared weighted spinor form (one transported plaquette per pair), and first kinetic coefficient ≤1/80 at original adjoint δ_ad≤1/60. This improves crude operator norm L-I estimate to genuinely derivative-small plus curvature-square. It may help a sharp fixed-cap variational threshold.

For an actual chiral ell2 zero φ, V†φ=−φ implies X†φ=−√H φ, with Q flip of Γ. Thus EXACT
E(φ)=2<φ,Wφ>=2<φ,(I−√H)φ>.
Also H=L+C2+C1, spin-grade C1 flips Γ, H_d=L+C2 preserves Γ and is actual positive by compression of H (≥γ). Let R_d=(H_d+t)^−1. The square-root resolvent identity and first offdiagonal term cancellation give on φ of fixed chirality
<φ,(√H−√H_d)φ>=−(1/π)∫_0∞ t^{1/2}<C1 R_d φ,R_H C1 R_d φ>dt.
Indeed use R_H=R_d−R_d C1 R_d+R_d C1 R_H C1 R_d and square-root integral √H−√H_d=−(1/π)∫ t^{1/2}(R_H−R_d), first term odd in chirality. This is a genuine quadratic-curvature correction, not linear commutator norm. The combination suggests controlling E directly from square-root lower, avoiding naive Q²/doubler error at first order. Still need sharp curvature form and quantitative weighted R_d bounds/actual refined lattice Sobolev to get the numerical Acrit; no completed threshold. In particular one cannot replace <sqrt H> by sqrt(<H>) in the needed lower direction (concavity goes opposite).


Final review scope: U13/B7 actual prior relative sign trace and smooth log-tail action convergence; coarse direct bound distinguished from new sharp-enough result.
