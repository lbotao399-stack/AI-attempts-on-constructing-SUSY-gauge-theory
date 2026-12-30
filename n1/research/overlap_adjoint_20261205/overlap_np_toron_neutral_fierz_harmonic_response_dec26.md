# Exact positive harmonic contribution to β-scaled raw neutral Fierz discrepancy
26 December 2026 UTC. Independent calculation on actual literal half-overlap, all-axis AP periodic-gauge fixed finite lattice, trivial external center, g=2/√β. Use root overlap_np_toron_neutral_fierz_ward_bridge_dec26.md Eq.(1),(5), fixed-volume log saddle and overlap_np_fixed_volume_toron_local_KS_dec26.md. No repository/score edits, physical κ, continuum transfer or nonperturbative anomaly claim.

## 1. Sign-definite determinant and vanishing leading singleton
Write actual centered R=D^-1−I on central invertible chart. GW implies ΓR+RΓ=0. Full odd Clifford basis decomposes uniquely
 R_{xy}^{ab}=Σ γμ vμ^{ab}(x,y)+Γγμ wμ^{ab}(x,y).
Real spinJ conjugation symmetry of actual D (donor Cliff.lean and measure) and the same symmetry of γ,Γγ imply all coefficients v,w REAL in a real adjoint color basis. Set Ci=C^-1=diag(ε,−ε). γμ Ci symmetric in full spin, Γγμ Ci antisymmetric. Therefore centered P=−R Ci gives q−rᵀ=−2 Σμ tμ wμ, tμ=(γμ Ci)_{+−}. Explicit t1=−iσ3, t2=−I, t3=iσ1, t4=−ε, so det(Σ tμ wμ)=Σ wμ². The exact Fierz discrepancy 2det(q−rᵀ) is hence 8Σ wμ²≥0 per ordered real color pair. This is NOT a Hermitian determinant assumption; reality from the donor makes it positive.

Axial singleton is linear in color-diagonal trace of pseudovector w, by gamma trace. About identity the normal first variation is proportional to ad A(k), traceless, so its color sum is zero. The harmonic second-order curvature variation derived below is proportional to ad F, also traceless (and coincident diagonal momentum oddness independently gives zero). Thus in β-scaled leading saddle both singleton responses vanish. This excludes their cancellation against the determinant; the full leading discrepancy is a sum of squared real pseudovector Gaussian coefficients.

## 2. Exact constant-link curvature response
For small constant Lie links Aμ, let aμ=−i ad Aμ (Hermitian color), AP momentum p, cμ=cos pμ, sμ=sin pμ, m=Σ(1−cμ)−1, ω=√(m²+Σs²), h=ω+m>0, k=γ·s. Set B=−1+Σ[1−cos(pμ+aμ)], Sμ=sin(pμ+aμ), Vspin=Σγμ Sμ, A_W=B+iVspin. Then
H²=A_W†A_W=R_s²+X+i[B,Vspin], R_s²=B²+Σ Sμ²,
X=Σ_{μ<ν} γμγν [Sμ,Sν].
X and [B,V] start at second order because p is scalar. Write X2=Σγμγν cμcν[aμ,aν], Y2=i[B,V]_2 and P=√H²=R_s+Δ, Δ2=(X2+Y2)/(2ω). Set Q=R_s+B, K=I−iVspin Q^-1. Exact D^-1=2P(P+B+iVspin)^-1. Algebra:
 (P+B+iV)K=2R_s+([B,R_s]+X−i[Q,V])Q^-1+Δ K.
Use inverse expansion through degree2; R_s K R_s^-1 contains only scalar/vector, hence grade3 arises from
 (X2+Y2)K0/(2ω²) − K0(X2−Z2)/(2ω h) − K0(X2+Y2)K0/(4ω²),
where K0=1−ik/h, Z2=i[Q,V]_2. Project to grade3: Y2,Z2 vector, k∧Y2∧k=0, so no contribution. Grade3 of X2 K0 and K0 X2 is −i X2∧k/h, and K0 X2 K0 is −2i X2∧k/h. First and last cancel, leaving exactly
 R_grade3^(2) = i/(2ω h²) X2∧k.
Using [aμ,aν]=−ad Fμν for constant curvature Fμν=[Aμ,Aν], and donor Γ=+γ1γ2γ3γ4, γμγνγρ=ε_{μνρσ} Γγσ on distinct indices, pseudovector coefficient
 wσ^(2)(p)=−i/(2ω h²) Σ_{μ<ν,ρ} ε_{μνρσ} cμ cν sρ ad Fμν.          (H)
This is exact lattice constant-field response, retains all Wilson factors and no continuum approximation.

Independent direct algebra regression in JS at p=(.4,1.2,−.7,.8), noncommuting real adjoint so3 matrices (chosen entries 0.1–0.4): build 12×12 A0=m+iγs, A1=Σ(sμ+iγμ cμ)aμ, A2=½Σ(cμ−iγμ sμ)aμ²; H² coefficients X1=A0†A1+A1†A0 and X2full=A0†A2+A2†A0+A1†A1. Exact P^-1 coefficients −X1/(2ω³), −X2full/(2ω³)+3X1²/(8ω⁵); form D1,D2, R2=D0^-1D1D0^-1D1D0^-1−D0^-1D2D0^-1 and project wσ=−tr_spin Γγσ R2/4. Formula (H) agrees max complex component residual 7.8543e−18, nonzero reference max .007486497. This is independent of the inverse rearrangement proof.

## 3. Harmonic saddle coefficient, strict nonzero at 4⁴
In actual central log saddle curvature scaled as √β F=2 F/g (since g=2/√β). The constant soft harmonic field F_soft/g is Gaussian with covariance C(α)/V per each of two real color directions transverse to common axis n. Here α=(1,u_j)/N_μ, C(α)=α∧ια/|α|² on plane components. This is the actual curvature of reduced minimizing field in log scaling, not arbitrary constant link perturbation: second-order curvature of minimizer equals constant-link commutator by orthogonality to exact periodic curls, as shown in local KS proof §3. R_grade3's second-order mixed b derivative therefore equals (H) after subtracting this exact-curl difference; the minimizing and constant-link configurations have same first-order tangent and their second-order difference has d1=0 (a flat infinitesimal shift/gauge, on which first linear grade3 response vanishes as Fierz Bcall is zero on flats). Thus the soft formula is unchanged by tree chart.

For x−y=−e4, Fourier parity retains only ρ=4 in (H). Define real
 Lμν= V^-1 Σ_{p∈AP} cμ cν s4²/[ω(ω+m)²], μ<ν≤3.
Then
 sqrtβ wσ(x,y) = −Σ_{μ<ν≤3} ε_{μν4σ} Lμν ad(F_soft/g)μν.
At x=x odd Fourier s gives zero, and color trace also zero. Different spatial pairs correspond to different σ, so no cross term. Frobenius real adjoint norm ||ad F||²_HS=2|F|². The two transverse real colors have E|Fμν/g|²=(2/V)(αμ²+αν²)/|α|². Fierz 8Σw² then gives extra harmonic variance
 C_harm = (32/V) E_log,α Σ_{μ<ν≤3} Lμν² (αμ²+αν²)/|α|².           (V)
This is positive if any Lμν≠0. On isotropic N^4 the log weight invariant under signed coordinate permutations implies E αμ²/|α|²=1/4; Lμν common L, so C_harm=48 L²/V. On actual 4^4 it is strictly >0 without numerics: AP p are ±π/4,±3π/4, sμ²=1/2 and cμ=±1/√2, m≥3−2√2>0. Let f(m)=1/[√(m²+2)(√(m²+2)+m)²]. log derivative=−m/(m²+2)−2/√(m²+2), and f''/f≥3/(m²+2)>0 (square of first derivative≥4/(m²+2), log second derivative≥−1/(m²+2)). Conditional on other signs, average cμ cν f(m) is a positive constant times f(m0−2c)−2f(m0)+f(m0+2c)>0 by convexity. Thus L>0 exactly.
Direct JS finite sums:
N=4 L=.004087563492724148, C_harm=.000003132782870072106;
N=6 L=.0078091320272883165, C_harm=.000002258612704430375;
N=8 L=.00934860081445539, C_harm=.0000010241758264222968;
N=10 L=.009987891672483368, C_harm=4.788383042940605e−7.
The 4^4 analytic proof establishes strict nonzero actual finite regulator; other values are numerical checks only and no β~log N extrapolation.

## 4. Exact normal nonzero-momentum contribution and total
For periodic nonzero gauge momentum k=p−q, ordinary canonical Fourier covariance Gμν(k) is inverse squared curl on transverse links (gradient direction dμ=1−e^{ikμ} removed), i.e. G=(I−d d†/|d|²)/|d|²; equivalent midpoint rephasing yields real sin covariance. Use normalized A(k)=V^-1/2 Σ_x e^-ikx A(x), q,p AP. The spin W1 vertex with its color ad A(k)/√V removed is
 Bμ(p,q)=[(γμ−I)e^{iqμ}+(γμ+I)e^{-ipμ}]/2.
H1μ=Γ Bμ, S0(p)=H0(p)/ωp. Exact sign derivative S1μ=(H1μ−S0(p) H1μ S0(q))/(ωp+ωq). D1=Γ S1/2, R1μ=−D0^-1(p) D1μ D0^-1(q). Let bσμ(k;r)=V^-1 Σ_{q∈AP} e^{iqr} [−tr_spin(Γγσ R1μ(q+k,q))/4]. Then spatial response R1 coefficient wσ(x,y)=V^-1/2 Σ_k e^{ikx} bσμ(k;r) ad Aμ(k), r=x−y. √β times g-normalized variation doubles this. Reality gives b(-k;r)=overline{b(k;r)}. Color summing HS² gives Σ_a||ad T_a||²=6. Thus exact frozen central harmonic-deleted contribution to β times discrepancy:
 C_norm = (192/V) Σ_{σ,k≠0,μν} bσμ(k;r) Gμν(k) bσν(-k;r),
where 192=8 Fierz ×4 βg² ×6 color. Depending Fourier index convention conjugate transposition of G occurs with corresponding b relabeling; formula means E(Σ bμ Aμ)(Σ bν(-k) Aν(-k)) with actual covariant curl G. C_norm≥0 (real Gaussian squared response). Leading normal axial singleton =0 because color trace ad A=0.
In log saddle normal and harmonic Gaussians independent and centered, so mixed quadratic terms zero exactly. Therefore on fixed isotropic 4^4, nearest time separation,
lim_{β→∞} β ⟨neutral discrepancy⟩ = C_norm +48 L²/V >0.
This compares full finite-regulator expectation against usual identity fixed-holonomy order-β^-1 tree correction; the harmonic difference is already strictly positive. The denominators of raw ratio (3) of root note tend the nonzero central reflected free value, so corresponding ratio deviation has finite positive/negative sign determined by that denominator and exact relation 1−ratio = discrepancy/(4 sym M). It is a finite-regulator correction at ordinary order g² after protection from 1/logβ, not a flat beyond-all-orders term. No continuum normalized coupling identity or spin2 κ result follows without uniform N and same-source matching.

At nearest time separation, central P03 is real strictly negative by exact finite sum in local KS §4; all other vector components vanish by AP momentum parity. Hence det q=det r=P03² on each of three diagonal colors, and sym M tends 3P03²>0. The raw neutral protected ratio in root Eq.(3) thus has expansion
 −Σ⟨AA⟩/(4⟨sym M⟩)=1−[C_norm+48L²/V]/[12 P03² β]+o(β^-1)
at 4^4, with strict negative first coefficient and explicit extra toron coefficient −4L²/(V P03²) relative to harmonic-deleted Gaussian. This is order β^-1 (g²) caused by the log-weighted saddle, not 1/logβ and not a continuum coupling coefficient.