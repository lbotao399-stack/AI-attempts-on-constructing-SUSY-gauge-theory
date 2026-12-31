# Actual overlap polar low packet to naive Dirac and removal of Wilson doubler components

Frozen December 31, 2026, 01:20 UTC. Deterministic conditional localization theorem source, not actual hard-event coverage. Combine B7-U13 discrete refined-Kato local-anchor interpolation receiver and sharp actual anchored plaquette curvature form with U13 continuum exact spin curvature constant. This note supplies the missing overlap polar-to-naive derivative estimates and avoids a sharp square-root operator lower bound. Actual raw admitted half-overlap and AP seams throughout; no interpolation of global gauge connection.

## 1. Local weak finite-action packet hypotheses

On the actual fine lattice let T_μ be the original covariant unitary link shift, δ_μ=1−T_μ, W_μ=1−(T_μ+T_μ†)/2, W=ΣW_μ, ∇_μ=(T_μ−T_μ†)/2, Q=Σγ_μ∇_μ. Actual Wilson X=W−1+Q, H=X†X≥γ I, ||X||≤C over entire admitted gauge support, physical V=XH^-1/2 unitary, D=(I+V)/2. Use E=Σ||δ_μψ||₂²=2<ψ,Wψ>. All fine lattice (dimensionless) norms. Assume a nonzero compactly supported actual spinor packet ψ in a lifted lattice box radius R_N→∞ with fixed enlarged box (say radius 4R_N+fixed stencil) still lifted inside periodic geometry. The actual plaquette maximal adjoint chord on this enlarged box is δ_N→0, and the total original Wilson plaquette energy there is bounded uniformly. Outside box only original fixed admissible gap/cap. Assume ||Dψ||₂=o(√E). These are explicit geometric/packet hypotheses, not asserted for every actual low mode. A true low eigenvector cut-off requires proving the stated overlap error; original overlap locality provides commutator estimates but actual concentration needed.

On compact support, standard nonsharp scalar discrete Sobolev plus elementary covariant diamagnetic inequality gives ||ψ||_{ell⁴}≤C√E. Direct proof via multilinear interpolation of nonnegative |ψ_i|: local hat L4 comparable from below, gradient Jensen ≤discrete scalar edge gradient, continuum Sobolev. Also ||ψ||₂≤C R_N ||ψ||₄≤C R_N√E by support size.

Let v(x) be sum of local actual plaquette chord norms on a fixed enlarged stencil. On weak box ||v||_{ell²}≤C by finite stencil and local bounded action. For every cross-direction elementary unit shift commutator (including +/− shifts), it is a plaquette transport error multiplicatively on a bounded translated endpoint. Thus for arbitrary φ supported in the weak box away from fixed boundary,
 ||[T_μ^s,T_ν^t]φ||₂² ≤ C δ_N Σ_x v(x)|φ_x|²
 ≤ C δ_N ||v||₂ ||φ||₄².
The same after any fixed finite left/right shifts and finite sums/products containing one actual commutator, with stencil enlarged once, by unitary path support. On full admitted lattice the corresponding op norm is uniformly bounded.

The actual H and H'=XX† have fixed finite range, positive gap γ and uniformly bounded norm. Their resolvents R_t=(H+t)^−1, R'_t satisfy
 |R_t(x,y)|+|R'_t(x,y)|≤C/(γ+t) exp[−c dist(x,y)]
uniform for t≥0, by finite-range geometric Neumann series about upper spectral bound (ratio bounded below1 uniformly t). The polar V is exponentially local by positive inverse-square-root functional calculus (same gap resolvent integral and finite-range X). Hence ℓ4 operator norms ≤C/(γ+t) for resolvents, ≤C for V, by row/column Schur/Young bounds. Furthermore on inputs supported in ψ's box their tails outside a fixed larger concentric box at distance ∼R_N have ℓ2 norm bounded by these constants times exp(−c' R_N)||ψ||₂ (also after compositions, slightly reduced rate). Tail error is o(√E), since ||ψ||₂≤CR_N√E. This lets use the weak local commutator bound on resolvent/polar inputs: split at an inner buffer, apply ℓ4 bound inside, uniform op norm outside. All t factors remain integrable. No global curvature action required.

## 2. Exact polar commutator controls naive slash

Since H'=VHV† and H'−H=XX†−X†X=−2[W,Q],
 [V,√H]=(√H'−√H)V
 = (1/π)∫_0^∞ t^{1/2} R'_t(H'−H) R_t V dt.
Exact positive square-root resolvent difference, no matrix commutation assumed. The localized commutator bound from §1 gives
 ||(H'−H)R_t Vψ||₂ ≤ C/(γ+t) [√δ_N ||ψ||₄+e^{−cR_N}||ψ||₂].
Apply R'_t op norm, integrate t^{1/2}/(γ+t)^2 finite. Thus ||[V,√H]ψ||=o(√E). Now exact identity
 2Q=X−X†=√H(V−V†)+[V,√H].
D normal (unitary V), ||(V−V†)ψ||≤2||Dψ||+2||D†ψ||=4||Dψ||. Hence ||Qψ||₂=o(√E). This bypasses any need to bound the leading curvature coefficient in √H itself.

## 3. Centered second differences and exact doubler removal

The actual naive Dirac square gives
 ||Q φ||²=Σ_ν||∇_νφ||²−Σ_{μ<ν}<φ,γ_μγ_ν[∇_μ,∇_ν]φ>
(up to equivalent sign convention for skew Clifford; absolute curvature estimate below). In particular for φ supported in the weak enlarged box, curvature commutator op norm on its support is O(δ_N), so Σ||∇_νφ||²≤||Qφ||²+Cδ_N||φ||². Take φ=∇_μψ (fixed enlargement). Since Q∇_μψ=∇_μ Qψ+[Q,∇_μ]ψ, centered shift norm≤1 and latter local defect commutator o(√E) by §1, we obtain
 Σ_{μ,ν}||∇_ν∇_μψ||²=o(E).

Set L=W+√H−I. Exact X†ψ=√H V†ψ and V†=−I+2D† give Lψ=Qψ+2√H D†ψ=o(√E). For each μ choose smooth real χ on [0,2] supported w≥5/4 and identically1 for w≥3/2. The operator C_μ=χ(W_μ) is a smooth periodic Fourier function of the single original unitary T_μ, because W_μ=1−(T_μ+T_μ†)/2. Its Fourier coefficients have finite moments of every fixed order. Show ||[L,C_μ]ψ||=o(√E): for any finite-range W or H, expand commutators with powers T_μ^n as the exact sum of |n| translates of [W,T_μ] or [H,T_μ]. Those are finite sums with a true plaquette commutator; on weak support use §1 bound in ℓ4. Truncate |n|≤R_N/c_1 so paths stay in weak buffer; sum absolute Fourier coefficients times |n| finite. Tail of |n|>R_N/c_1 is O_M(R_N^-M)||ψ||₂ by rapid Fourier decay and uniform op norms, hence o(√E). For √H use exact commutator integral
 [√H,C_μ]=(1/π)∫_0^∞ t^{1/2} R_t[H,C_μ]R_t dt,
and localized resolvent ℓ4/tail bounds as above. This proves the desired commutator estimate without a spectral gap of W_μ at the cutoff.

On range C_μ, W_μ≥5/4, and W≥W_μ, √H≥√γ. Thus <C_μψ,L C_μψ>≥(1/4+√γ)||C_μψ||². But L C_μψ=C_μ Lψ+[L,C_μ]ψ=o(√E), so C_μψ=o(√E). Exact scalar inequality on w∈[0,2],
 w²≤4(2w−w²)²+4χ(w)²
(first term suffices w≤3/2, second w≥3/2), applied to W_μ and exact 2W_μ−W_μ²=−∇_μ² gives ||W_μψ||²=o(E). Then δ_μ=W_μ−∇_μ and elementary fixed commutators imply
 Σ_{μ,ν}||δ_νδ_μψ||²=o(E):
expand product in W,∇, use bounded W,∇ and W_μψ small, commute the single Wν∇μ term producing o√E elementary defect. Finally exact identity E=Σ||∇_μψ||²+Σ||W_μψ||² gives centered kinetic energy E−o(E). All estimates handle localized AP seam as ordinary unitary sign in lift.

## 4. Conditional sharp actual lattice action threshold with B7 interpolation

Use the actual main curvature term of the naive Q² formula directly; NO sharp sqrt(H) lower estimate needed. Expand [∇_μ,∇_ν] into 1/4 of four signed oriented true plaquette commutators, transport each endpoint ψ back to anchor. Difference from anchor ψ is bounded by finite edge increments and local plaquette chords. Quadratic error ≤C(Σ v²|ψ|²)^1/2 √E + Cδ_N Σ v|ψ|²=o(E), since ||ψ||4²≤CE and local v ℓ² bounded. Replace Ad U_p−1 by ad log U_p, error Oδ_N v. Define signed averaged local F_μν(x) as quarter sum of four true oriented SU2 plaquette Lie logs transported to x, with original fundamental generator t_a=−iσ_a/2. Convex Jensen and each plane plaquette four-corner incidence yields
 Σ_x Σ_{μ<ν}|F_μν(x)|²≤Σ_p |log U_p|²≤(8+o(1)) E_W(weak enlarged box)
because E_p=1−cos(|log U|/2). On ψ of one chirality, actual spin curvature operator norm ≤√(8/3)|F_σ(x)| from exact six-dimensional Kramers trace proof in continuum threshold note. If ψ has both chiralities, same operator norm ≤√(8/3)|F(x)| on total block (max of the two coupled norms), so also valid. Since Qψ=o√E, centered energy E−o(E), Cauchy yields
 E ≤√(8/3)√(8 E_W) ||ψ||_{ell4}²+o(E).
In particular bounded local E_W gives E=O(||ψ||₄²), and V pairing≤C||ψ||₄². Thus all derivative hypotheses of independently reviewed B7-U13-actual-discrete-refined-Kato-local-anchor-interpolation-receiver-dec31.md are now satisfied: small δ, A=Q=o√E, W and second forward differences o√E. Its exact local anchored vector interpolation and globally patched scalar modulus yield
 S_4 ||ψ||_{ell4}²≤(3/4+o(1))E
with sharp S_4=4π√(2/3). This is purely scalar continuum Sobolev on compact patched modulus, not global continuum gauge interpolation. Combining gives
 liminf E_W(weak enlarged box) ≥ 8π²/9.
Indeed cancel E>0 and use S_4/(3/4)/√(8/3)=8π/3, square and divide by8. Strictly above actual B7 large-action atlas threshold 32π²/45 by factor5/4. This is a genuine conditional deterministic LOCAL ACTUAL LATTICE nearzero-packet threshold, no smooth continuum gauge limit assumed.

Not proven: every source-bearing hidden strictly positive nearzero direction admits such compact packet with ||Dψ||=o√E, or local δ→0 and bounded E_W (large action automatic threshold but atlas must capture it), or its action is on actual STRONG faces. B7 bare hard-roster donor counts only r_p≥8t_N; smooth shrinking packets can accumulate Wilson energy through all weak faces. Need actual coarse hard owner capture at packet scale or separate weak cumulative-action source. The theorem alone does not yield native spectral count, probability, all-history high gap or matched fractional closure. No score.