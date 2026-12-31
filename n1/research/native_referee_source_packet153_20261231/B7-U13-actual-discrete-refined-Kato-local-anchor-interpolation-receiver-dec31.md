# Discrete refined Kato receiver by local anchor interpolation on the actual link field

Frozen December 31. New deterministic interpolation proof under explicit polar-to-naive derivative hypotheses; not yet a full actual overlap small-action threshold. No continuum gauge connection interpolation or assumed globally smooth gauge. Intended to combine U13 sharp continuum harmonic-localization threshold (8π²/9 in actual Wilson energy units) and actual small admissible plaquette cap. Work in fine lattice units with actual AP spin seams, local support contained in a lifted finite box; compactly supported cut-off spinor ψ in that lift (fixed finite enlargement allowed), extend zero outside for scalar Sobolev. All local path transports use original spinblind adjoint links. Need genuinely small plaquette log cap δ→0 on the enlarged support (or fixed cap with quantified errors), not arbitrary hard configurations.

## 1. Local anchor construction with a globally continuous scalar

Let T_μ be true unitary covariant translation and δ_μ=1−T_μ, centered ∇_μ=(T_μ−T_μ†)/2, W_μ=1−(T_μ+T_μ†)/2, A=Σ γ_μ∇_μ, E=Σ||δ_μ ψ||₂². Let R_i be sum of actual plaquette log chord norms in a fixed enlarged unit-cell stencil around vertex i (enlargement large enough all local anchor paths below). Assume sup R_i≤Cδ; V=Σ R_i|ψ_i|². Then Σ R_i² |ψ_i|²≤Cδ V.

Use globally defined standard multilinear hat weights w_i(y)=∏_μ (1−|y_μ−i_μ|)_+, whose sum at each y is1 with only the 16 vertices of containing unit cube active. Choose smooth scalar nonnegative partition φ_k(y) over lattice anchors k with uniformly bounded derivative and fixed support radius, sum1 (fixed compact bump positive on unit neighborhood divided by periodic sum). For each anchor k, choose fixed bounded-length coordinate paths from every vertex i in its needed fixed neighborhood to k, with actual parallel transport U_{k←i}, and put local vector interpolant Ψ_k(y)=Σ_i w_i(y) U_{k←i} ψ_i. Use one fixed path per k,i on its entire neighborhood, so Ψ_k is continuous and piecewise differentiable there; no path derivative. Spin seams on the local lift consistent. Define GLOBAL scalar

 u(y)=Σ_k φ_k(y) |Ψ_k(y)|.

It is continuous, compactly supported in fixed enlargement, belongs to H¹; no need construct global interpolated vector/gauge bundle. For anchors k,l simultaneously active at y, U_{k←l} Ψ_l differs from Ψ_k by at most C Σ_i w_i R_i |ψ_i|: loops from bounded actual coordinate paths contain bounded number of original plaquettes, each unitary holonomy difference ≤sum of its adjoint chords, all already in enlarged R_i. Thus norms differ by same bound. At a.e. y,

 ∇u=Σ_k φ_k ∇|Ψ_k| + Σ_k ∇φ_k (|Ψ_k|−|Ψ_{k0}|),

with any active k0, since Σ∇φ=0. Last error has L² norm²≤Cδ V by bounded overlap, Jensen and finite neighbor summation. First term energy ≤Σ φ_k |∇|Ψ_k||² pointwise by convexity. All comparisons are gauge-unitary, no taking derivative of gauge frames or hard selectors.

## 2. Sharp-one integrated gradient and approximate ordinary Dirac of anchor interpolation

On each unit cube, ∂_μ Ψ_k is the multilinear transverse weighted sum of edge increments U_{k←i+μ}ψ_{i+μ}−U_{k←i}ψ_i. Replace each by U_{k←i}(T_μ ψ_i−ψ_i) with a bounded local holonomy loop error O(R_i |ψ_{i+μ}|). The enlarged R can absorb endpoint-neighbor labels. Jensen on the nonnegative transverse weights, then integrate over cube. Each transverse hat weight has integral 1/2 per coordinate; each physical μ-edge occurs in exactly 2³ adjacent cubes, so total coefficient for its actual ||δ_μψ_i||² is EXACTLY ONE (anchor partition sums1; no multiplicity C on leading energy). For every fixed ε>0, Young on holonomy errors yields

 ∫ Σ_k φ_k ||∇Ψ_k||² ≤ (1+ε) E+C_ε δ V.

For ordinary flat Dirac of the local vector (no new gauge connection), compare ∂_μ Ψ_k to multilinear interpolation of actual centered ∇_μψ at both μ endpoints. On lower vertex i the forward oriented edge increment d=(T_μ−1)ψ_i is exactly ∇_μψ_i−W_μψ_i. On upper vertex transported to i, d=T_μ ∇_μψ_i+T_μ W_μψ_i. Thus the difference from affine blending of these centered derivatives is a weighted combination of W_μ on the endpoint sites. Path changes for transported ∇ values cost local curvature × gradient, squared ≤Cδ² E; original edge holonomy error above ≤CδV. Interpolate A directly at vertices (γ commutes adjoint color transports) and use Jensen, fixed four axes, to obtain

 ∫ Σ_k φ_k ||slash∂ Ψ_k||²
   ≤ C[||Aψ||²+Σ_μ||W_μψ||²+δ V+δ² E].

Here constants need not be sharp because this term will tend to zero relative to the main norm. All path errors use finite stencil actual small plaquette logs and hold for arbitrary local absolute gauge potential.

## 3. Pointwise refined Kato and scalar Sobolev, retaining sharp coefficient

The continuum/flat POINTWISE algebraic refined Kato for spinors is applicable separately to each differentiable local Ψ_k with ordinary derivative: for every ε>0,
 |∇|Ψ_k||² ≤(3/4+ε)||∇Ψ_k||²+C_ε||slash∂ Ψ_k||²
in dimension4. This is the exact Clifford kernel projection calculation in U13-actual-adjoint-continuum-harmonic-localization-sharp-action-threshold-dec31.md (approximate variant); no continuum equation assumed here. At almost every point in zero set the scalar norm gradient is zero. Combine local Jensen, partition error and §2 with fixed small ε to get

 ||∇u||₂² ≤ (3/4+O(ε)) E
      + C_ε[||Aψ||²+Σ||W_μψ||²+δ V+δ² E].

Use sharp SCALAR continuum 4d Euclidean Sobolev on compact u: ||u||_4² ≤ (√6/(8π)) ||∇u||₂². This is not interpolation of original gauge connection; only scalar norm uses continuum theorem.

Compare u to piecewise-constant scalar ar f(y)=|ψ_i| at the lower cube anchor. Finite path comparisons inside cube give pointwise difference bounded by a fixed finite sum of neighboring covariant edge difference norms plus R_i|ψ_i|. Integrating fourth powers,

 ||u−ar f||_{L⁴} ≤ C Σ_μ||δ_μψ||_{ell⁴}+C δ||ψ||_{ell⁴}.

For a finitely supported lattice vector χ, discrete scalar Sobolev gives ||χ||_{ell⁴}²≤C Σ_ν||δ_ν χ||₂² (absolute value obeys elementary covariant diamagnetic inequality). This nonsharp lattice version follows directly by multilinear interpolation of nonnegative |χ|: its L⁴ controls ell⁴ with fixed constant (small cube region near each vertex hat value bounded below), its scalar gradient L²≤discrete gradient by same Jensen edge integral, then ordinary continuum Sobolev. Apply to χ=δ_μψ. Therefore

 ||u−ar f||₄
   ≤ C (Σ_{μ,ν}||δ_νδ_μ ψ||₂²)^{1/2}+Cδ||ψ||₄.

This is the precise magnitude interpolation lower needed in sharp threshold, not assumed that arbitrary lattice norm interpolation preserves L⁴ exactly.

Consequently, on a family of localized actual spinors satisfying δ→0, E+V=O(||ψ||_{ell⁴}²), and
 ||Aψ||²+Σ||W_μψ||²+Σ||δ_νδ_μψ||²=o(||ψ||_{ell⁴}²),
the scalar norm comparison is ||u||₄≥(1−o)||ψ||₄. Taking ε fixed then arbitrarily small (or sequential), obtains the discrete asymptotic SHARP refined Kato Sobolev inequality

 ||ψ||_{ell⁴}² ≤ (3√6/(32π)+o(1)) E.

This is the exact continuum refined constant 3/4 times sharp scalar Sobolev, without globally interpolating gauge field. If only W_total ψ=o(||ψ||₄), the actual anticommutator plaquette estimate below can imply all individual W/second differences; A control still needed.

## 4. Actual Wilson mixed second-difference reduction and sharp curvature form (partial)

With δ_μ=1−Tμ and Wμ=δμ†δμ/2, for any μ≠ν

 4<ψ,WμWνψ>=<δνδμψ,δμδνψ>+<δμψ,[δμ,δν†]δνψ>.

First term =||δνδμψ||²+<δνδμψ,[δμ,δν]ψ>. Actual bounded-shift plaquette commutator applied to ψ has squared norm≤CδV; op norm of [δμ,δν†]≤Cδ. Since ||δνδμψ||≤2√E, real error ≤C√δ(E+V). Thus real anticommutator form controls each mixed second diff squared up to this same error. Also ||δμ²ψ||=2||Wμψ|| exactly (unitary Tμ). Expanding ||Wψ||² with W=ΣWμ gives

 Σ||Wμψ||²+Σ_{μ≠ν}||δνδμψ||² ≤ C||Wψ||²+C√δ(E+V).

For exact original Wilson X=W−1+A, A=Σγμ∇μ antiHermitian,

 X†X=I+Σ_{μ<ν}{Wμ,Wν}−Σ_{μ<ν}γμγν[∇μ,∇ν]+[W,A].

The first anticommutator forms nonnegative mixed derivative squares modulo O√δ(E+V) as above. [W,A] form same error by δ†[δ,∇]+[δ†,∇]δ, because both commutators actual plaquettes; its vector norm ≤C√δ(√E+√V) if needed. Main [∇μ,∇ν]=¼ Σ_{s,t=±} st [Tμ^s,Tν^t], actual oriented plaquette loop with transported endpoint ψ. Replace endpoint by anchor, using edge increments and local chord errors; quadratic error ≤C√δ(E+V). Replace adjoint holonomy−I by its local Lie log, second-order error≤CδV. Thus leading actual local curvature forms the signed average Fμν(x)=¼ sum over four oriented μν plaquette logs transported into x frame, with exact orientation signs. Convex Jensen in each plane and each plaquette counted four corners gives Σ_xΣ_{μ<ν}|Fμν(x)|²≤Σ_p |log U_p|²≤(8+o(1))Σ_p original Wilson E_p on enlarged support (SU2 E_p=1−cos(|F|/2)). This supplies sharp Weyl curvature quadratic form on ψ, up to O√δ(E+V) errors, in the X†X−I expression. It does NOT yet give sharp sqrt(X†X) lower quadratic form with same constant (operator noncommutation must be handled), nor does Dψ small by itself prove Wψ,Aψ small as required §3.

U13 independently attacking overlap polar-to-naive estimates; the exact interpolation receiver here states the needed derivative inputs and avoids any unproved continuum gauge interpolation. To turn into actual localization threshold 8π²/9, require these derivative/square-root bounds uniformly on actual localized low packets, actual cap δ→0 or explicit numerical margin, and actual energy-to-genuine strong owner conversion. No hard pressure coverage or score from this conditional lemma alone.