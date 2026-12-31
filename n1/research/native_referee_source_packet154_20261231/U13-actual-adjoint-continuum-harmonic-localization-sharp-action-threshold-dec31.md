# Sharp continuum adjoint-Weyl nearzero localization energy threshold (prospective hard-owner geometry)

Frozen December 31, 2026, 01:14 UTC. This is a continuum finite-energy estimate with exact constants, not a proof of lattice positive-normal Schur coverage or hard-owner action capture. It is relevant because its numerical threshold exceeds the independently accepted large-action hard atlas threshold 32π²/45. No score.

## Conventions and statement

Use Euclidean R^4, Hermitian Clifford matrices γ_μ with {γ_μ,γ_ν}=2δ, skew covariant derivative ∇_μ=∂_μ+ad A_μ, and Dirac slash D_A=Σγ_μ∇_μ. Color generators t_a=−iσ_a/2 obey [t_a,t_b]=ε_{abc}t_c, fundamental Tr(t_a t_b)=−δ_ab/2. Curvature F=Σ_{μ<ν,a} F_{μν}^a dx^μ∧dx^ν t_a, |F|²=Σ_{μ<ν,a}(F_{μν}^a)^2. For smooth sampled fields the original Wilson bare plaquette energy E_p=1−(1/2)Tr U_p has expansion a^4 Σ_a(F_{μν}^a)^2/8, so continuum normalized raw action E_W=(1/8)∫|F|². This is the standard factor corresponding to original gauge_weight.md fundamental Wilson factor exp[(β/2)Tr U] with unnormalized fundamental trace, β=4/g² in these conventions. A smooth BPST charge one gives E_W=2π², consistent with original strong-face note normalization. The extra admissibility weight is separate, not included in E_W.

For any adjoint Weyl spinor ψ on R^4 of finite covariant H^1 / L^4, with sufficient decay or compact support for the integrated Weitzenbock identity, write ε=||D_A ψ||_2/||ψ||_4 (nonzero ψ). Let F_σ be the chirally coupled selfdual or antiselfdual part of F. Then
 ||F_σ||_2 ≥ [ (4/3)(√S_4−ε/2)_+² − ε² ] / √(8/3),
 S_4=4π√(2/3).
The lower bound may of course be replaced by zero if negative. In particular for harmonic Weyl ψ, or a scale-invariant approximate harmonic concentration sequence ε→0,
 liminf E_W ≥ 8π²/9 > 32π²/45.
All norms reference the actual color adjoint inner product; no coupling g multiplying F separately since A is connection in link exponent convention.

## 1. Sharp adjoint chiral curvature operator norm

In standard orientation choose real 't Hooft symbols η^i_{μν} (or anti-selfdual symbols for opposite chirality) with Σ_{μ<ν}η^i_{μν}η^j_{μν}=2δ_ij. Expand F_σ=Σ_i η^i F_i, F_i∈R^3 in color coordinates, so |F_σ|²=2Σ_i|F_i|². On the chosen Weyl spin2, γ_μγ_ν|_σ (μ≠ν) equals i η^i_{μν} σ_i up to fixed orientation-compatible signs/rotation; the noncoupled duality has zero contraction. The curvature coupling in negative slash-square is therefore, up to harmless overall sign, 2Σ_i σ_i⊗J(F_i), where J(F_i)=i ad(F_i) is Hermitian spin-one color generator. Exact color trace Tr_3[J(u)J(v)]=2 u·v by the cross-product matrices; exact spin trace Tr_2 σ_i σ_j=2δ_ij. Consequently the Hermitian six-complex-dimensional curvature operator R has Tr R=0 and Tr R²=16Σ_i|F_i|².

There is a genuine antiunitary Kramers symmetry: spin pseudoreal operator iσ_2 times complex conjugation sends σ_i→−σ_i and squares to −1; color adjoint representation is real, so ordinary conjugation sends Hermitian i ad(F_i)→−i ad(F_i). The combined single antiunitary (iσ_2⊗I_3) global conjugation commutes with every σ_i⊗J(F_i), squares to −1. Thus R has doubly repeated real eigenvalues λ_1,λ_2,λ_3, with Σλ=0 and Σλ²=8Σ_i|F_i|². For any one λ_j, the sum of squares of the other two is ≥λ_j²/2, so λ_j²≤(2/3)Σλ². Therefore
 ||R||≤(4/√3)√Σ_i|F_i|² = √(8/3)|F_σ|.
This improves the triangle constant √6. The factor is sharp for isotropic spin/color coupling where the spin-half⊗spin-one decomposition gives eigenvalues proportional to 1 and −2, double degeneracy retained. No instanton solution assumption.

## 2. Refined Kato with exact approximate Dirac error

At a point ψ≠0 let u=ψ/|ψ|, A=(∇_μ ψ)_μ. Clifford contraction C(A)=Σ γ_μ A_μ has CC†=4I (acting between the Weyl product spaces). Let P=I−C†C/4 be orthogonal projection onto ker C. For any unit real covector v, ||v⊗u||=1 and ||C(v⊗u)||=||γ(v)u||=1 by Clifford. Thus ||P(v⊗u)||=√3/2 and ||(I−P)(v⊗u)||=1/2. The directional derivative of |ψ| is Re⟨v⊗u,A⟩, because ∇ is metric. Consequently pointwise
 |d|ψ||≤(√3/2)||P A||+(1/2)|| (I−P)A||
 with ||(I−P)A||=||D_A ψ||/2.
In particular the harmonic estimate is |d|ψ||²≤(3/4)||∇ψ||². For approximate harmonic use the relaxed (slightly weaker but sufficient)
 ||d|ψ|||_2≤(√3/2)||∇ψ||_2+(1/2)||D_A ψ||_2.
This holds almost everywhere at zero set by standard regularized modulus. Note the refined pointwise estimate actually permits error coefficient 1/4 in displayed L² estimate; use 1/2 conservatively.

## 3. Sobolev, Weitzenbock, localization scaling

Use sharp scalar Aubin–Talenti Sobolev inequality on R4 (Talenti 1976, https://math.jhu.edu/~js/Math646/talenti.sobolev.pdf): ∫|du|²≥S_4 (∫|u|⁴)^(1/2), S_4=4π√(2/3). Exact value also follows evaluating optimizer u=(1+|x|²)^−1, for which ∫u⁴=π²/6 and ∫|du|²=4π²/3. Applied to |ψ| and §2,
 ||∇ψ||_2/||ψ||_4 ≥ (2/√3)(√S_4−ε/2)_+.
The integrated Weitzenbock identity -D_A²=∇*∇+R (sign convention of R irrelevant for norm) gives
 ||∇ψ||²_2 ≤ ||D_A ψ||²_2 + √(8/3)||F_σ||_2 ||ψ||²_4,
by the actual pointwise norm above and Hölder. Combine to obtain stated inequality. At ε=0, (4/3)S_4/√(8/3)=8π/3. Squaring and dividing by8 yields Wilson energy ≥8π²/9. Compare B7 threshold A>32π²/45: ratio (8/9)/(32/45)=5/4, strict 25% margin at exact continuum harmonic.

For a normalized localized spinor concentrated in a ball radius r, ||ψ||_4≥c/r from its L² mass in dimension4, so an approximate Dirac error o(1/r) suffices. Multiplying by smooth cutoff φ introduces slash-∇φ ψ; if outer cutoff tail is small in that scaled ratio, theorem applies to localized packet. Scale covariance leaves E_W and ε invariant. The theorem does not require nonzero topology: balanced hidden harmonic spinors also satisfy this curvature threshold.

## 4. Missing actual lattice/owner conversion

To exploit the strict margin for original lattice nearzero hidden directions, need actual covariant interpolation/rescaling of low overlap modes with control of approximate continuum D_A error in the above critical norm, and actual gauge curvature interpolation preserving original cumulative plaquette energy with error smaller than margin. Global weak-admissible plaquette cap alone is not that convergence; previous local square-root gradient estimate has nonsharp constants, and shrinking packet radius may be microscopic. In addition B7 large-action bare atlas counts only STRONG faces r_p≥8t_N, not all plaquette energy. A smooth shrinking instanton sampled far below its size may have small chord on every fine face and substantial total continuum energy. Must show actual hard owner at suitable blocking scale captures enough of that cumulative energy (or separately extend positive strong source to cumulative weak action), with original full support, no double spending reserves. No generic Uhlenbeck small-action threshold compared to the quantitative atlas assumed. If these actual source/geometric suppliers are later proven, this continuum threshold gives the desired strict numeric action margin for localized hidden packets on either index branch. It does not estimate actual probability, all near-zero modes or observer injectivity by itself.