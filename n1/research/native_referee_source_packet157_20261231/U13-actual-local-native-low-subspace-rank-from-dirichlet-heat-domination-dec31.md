# Actual local native low-subspace rank, with Dirichlet heat domination and precise cutoff leakage

Frozen December 31, 2026, 01:25 UTC. Deterministic finite-lattice theorem on original admitted adjoint overlap field, no small plaquette or continuum interpolation needed. Uses actual weighted polar kinetic form derived and independently accepted in U13-actual-low-mode-local-weighted-plaquette-square-root-gradient-dec30.md (squared low-height improvement). Local participation dimension bound, not global bare spectral count, hard localization, adaptive paired source or score.

## 1. Supported low-energy subspace, all linear combinations

Let Ω be actual fine lattice box of radius R≥1 in a periodic/AP lift, with fixed larger concentric box Ω' still in a lift. All spin/color at each site retained (dimension12). Let L0 be actual Dirichlet covariant Laplacian on Ω, defined as compression of Σ(1−T_μ)†(1−T_μ) to zero extension outside Ω. This includes all edges from Ω to exterior in the form (no dropped boundary kinetic). Fix any finite linear subspace ℒ of spinors supported in Ω satisfying ||Dψ||₂≤u||ψ||₂ for EVERY ψ∈ℒ, not merely for chosen basis vectors. Original actual half-overlap D need not preserve this local subspace. The known deterministic local weighted polar form gives for every ψ∈ℒ
 <ψ,L0 ψ> = E(ψ) ≤ C<ψ,Ṽ_U ψ>+C||Dψ||²
 ≤ C<ψ,(Ṽ_U+u²)ψ>,
where Ṽ is positive scalar sum of actual nearby adjoint plaquette chords convolved at true exponential rate, C universal on admitted gap. Define L=L0+R^-2 I>0 and M=Ṽ_U+u²+R^-2 on Ω. Then <ψ,Lψ>≤C<ψ,Mψ> on all ℒ. Map to dimension-preserving L^{1/2}ℒ, so by minmax actual positive B=L^-1/2 M L^-1/2 has at least dimℒ eigenvalues ≥1/C. Hence
 dimℒ ≤ C² Tr B².
No native mass positivity conditioning or statistical law.

## 2. Exact local covariant Dirichlet Green Hilbert-Schmidt bound

Write L0=8I−ℐ_U, where ℐ_U is adjacency sum over allowed internal directed unitary link shifts on Ω. Boundary diagonal 8 unchanged because zero extension. The heat kernel expansion e^{-t L0}=e^{-8t}Σ_n(t^n/n!)ℐ_U^n holds at fixed finite Ω. Each path contributes unitary transporter (AP sign modulus1) and every matrix block norm is bounded by the scalar count of corresponding allowed paths. Thus
 ||(e^{-t L0})_{xy}||≤p_t^{Dir,scalar}(x,y)≤p_t^{Z⁴}(x,y)
where only paths in the lifted Ω remain in Dirichlet kernel, hence scalar positivity gives second inequality. In particular diagonal block trace ≤12 p_t^{Z⁴}(0,0)≤C(1+t)^-2, from exact Fourier formula (2π)^-4∫_{[-π,π]^4} exp[-2tΣ(1−cos k_μ)] dk and 1−cos k≥c k². No independent gauge averages or extension of actual gauge field.

Let G=L^-1. Exact G selfadjoint, (G²)_{xx}=Σ_y G_{xy}G_{xy}†, and
 Σ_y ||G_{xy}||_HS²=Tr(G²)_{xx}=∫_0^∞ t e^{-t/R²}Tr(e^{-t L0})_{xx} dt ≤ C log(2+R)
uniform deterministic x, by splitting t below1, [1,R²], and tail. This logarithm is deliberate conservative (critical dimension4); no unproved uniform CLR estimate.

Since M diagonal nonnegative scalar on spin/color,
 Tr B²=Tr M G M G=Σ_{x,y∈Ω} M_x M_y ||G_{xy}||_HS²
 ≤Σ_x M_x² Σ_y||G_{xy}||_HS²
 ≤C log(2+R) Σ_x M_x²,
using 2M_x M_y≤M_x²+M_y² and G selfadjoint symmetry.

The actual Ṽ convolution on Ω is split into plaquettes in Ω' and those at distance at least cR outside its interior enlargement. For inside, ℓ² convolution bound (exp row sum finite) gives Σ_{x∈Ω}Ṽ_inside(x)²≤CΣ_{p∈Ω'} r_p²≤C E_W(Ω') since actual adjoint chord ≤2 fundamental chord, fundamental chord²=2 E_p, E_p=1−Tr(U_p)/2. Outside, global admitted cap gives pointwise tail ≤C e^{-c'R} after reducing exponent to absorb polynomial shell count; finite-period distances use chosen lifted geometry. Thus outside squared sum≤CR⁴e^{-cR}. Also |Ω|≤CR⁴ and Σ_x (u²+R^-2)^2≤C[(uR)^4+1]. Therefore
 dimℒ ≤ C log(2+R) [E_W(Ω')+1+(uR)^4],
absorbing R⁴e^-cR into constant. All constants fixed by actual original admissible gap, not bare volume; R≥1 and same standard local lift.

## 3. Exact cutoff leakage from actual global native spectral subspace

It is NOT valid to assume arbitrary cutoff of a native low vector still satisfies the same ||Dψ||≤u||ψ||. The actual D has uniform exponentially local kernel on original admitted gap (positive polar integral and geometric resolvent). For scalar lattice cutoff χ between0 and1 with support Ω and Lipschitz ≤C_χ/R on lattice graph, exact kernel of [D,χ] has factor χ(y)−χ(x); Schur row/col gives
 ||[D,χ]||_{2→2}≤C C_χ/R
using exp locality and finite first distance moment. Let E_b actual spectral orthogonal projector of normal half-overlap D on c≤b. For ψ in ran E_b, ||Dψ||≤b||ψ||. Choose a linear subspace L_vis⊂ran E_b with uniform localization lower ||χψ||≥c_*||ψ|| for ALL ψ∈L_vis (for example spectral subspace of E_b χ² E_b at eigenvalues ≥c_*² on ran E_b; fixed c_*>0). Then multiplication by χ is injective on L_vis, and for φ=χψ
 ||Dφ||≤||χ Dψ||+||[D,χ]ψ||≤c_*^-1(b+C/R)||φ||.
The image is a genuine compactly supported subspace satisfying §1 for every linear combination. Therefore
 dim L_vis ≤ C log(2+R)[E_W(Ω')+1+c_*^-4(bR+C)^4].
For fixed nontrivial localization c_* and bR bounded this is logarithmic in packet radius times local action, even rough admitted gauge. This controls actual number of low directions carrying uniformly significant mass in THAT local box, not full native low rank, no assertion all low eigenvectors localize, no probability or summable hard-owner volume bound. In particular a selected single basis vector's concentration does not imply a whole subspace localization lower; the spectral cutoff χ² criterion above is the precise subspace version.

This can feed a genuine hard-owner augmented observer only if its true source-bearing localized residual range satisfies a localization criterion of this kind AND actual paired source registration for a physical spanning set/weighted row read on that same owner. The theorem does not produce such adaptive spectral rows. Bare total energy in large UV boxes may diverge; no extrapolation to whole lattice rank or score.