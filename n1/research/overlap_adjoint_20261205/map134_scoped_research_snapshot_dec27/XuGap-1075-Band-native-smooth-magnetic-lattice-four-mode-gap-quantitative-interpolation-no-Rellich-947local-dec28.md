# Quantitative smooth-to-native-overlap magnetic comparison without a Rellich subsequence

Signed 947local, 28 Dec. This replaces the compactness argument of original #1075 Band §3 by explicit low-energy interpolation under the SAME native transported uniform symbol / stationary estimates. It is a mathematical proof, not Lean compiled. Exact Band e176c6c964288af87196c09aca8254ffd5346b38, Pair0f4334c04f2629329b591f6da73ff810f4751549 (merged fd51be19139e4eccc88401304d7f292a406dc87c); original smooth occupied symbol Bands overlap_occupied_bands_dec24.md f7332454fb005e30cec2a97a8cb97eaced2631b5 (1)–(5), §3; stationary overlap_occupied_stationary_dec24.md be6db9289afcec35ad04616a858153b785a437dd. Use fixed magnetic P, periodic spin, exact center cocycle and smooth fixed reference connection with continuum four-plus kernel and fixed gap supplied e.g. XuGap-1075-magnetic-four-zero-columns-explicit-Landau-Schur-no-index-theorem-947local-dec28.md. Actual native terminal link patch perturbation ≤n^-4 per link. No new physical A fit. The global admitted-reference rank congruence Bands(6) is still imported where needed in original integration; this note only replaces the smooth-patch four-mode proof.

## 1. Actual free and native matrix estimates retained

Let a=1/n be the unit-side lattice spacing, H=P_M(U) the smooth-width occupied projection at M=L^N (N≥1), F the stationary graph orthogonal projection in Band §2. Define D_n=D_F=P_+F+P_-(1−F) and D_M^0(p)=1/2[1+Γ(2P_M(p)−1)] for the FREE symbol with four convolutions M θ_M=1. It is important that the slope is the original smooth symbol, not measured one-box symbol. Bands(4) gives D_M^0(0)=0 and ∂_μ D_M^0(0)=iγ_μ/2. Write Fourier convention D_M^0(p)=Σ_r K_M(r)e^{ip·r}. Thus

 Σ_r K_M(r)=0,      2 Σ_r r_μ K_M(r)=γ_μ.

Uniform analytic strip (5) gives Σ_r (1+|r|)^k e^{c|r|}||K_M(r)||≤C_k, all fixed k, independent of M (smaller c). The free lower singular bound |D_M^0(p)|≥c|p| on the centered cube is already Band §2, from the true graph pole.

Covariantize K_M(r) by the actual order-averaged coordinate transports on the cover, with the original magnetic twists and periodic spin. Call this ~D_n. Band §2 gives

 ||D_n−~D_n||≤C_L n^-2.

Indeed transported involution differs from exact squared identity by O(n^-2) on the smooth sampled plaquette bound; projection normalization and stationary geometry have O_L(n^-2) absolute row/column bounds. Perturbing every raw link by n^-4 changes the transported coefficients by O(n^-4) with first path moment. This error may be included in the preceding norm. No derivatives of the perturbed links are needed. We can henceforth expand ~D_n using the fixed smooth reference transport, not rough perturbation. The O_L(n^-2) operator error costs only O_L(n^-1) after multiplying by 2n, made arbitrarily small for n sufficiently large after L.

Fix finitely many smooth charts of the continuum bundle with compact nested interior margins, and a scalar real smooth partition χ_i with Σ_i χ_i²=1 (ordinary partition normalized by square root of sum squares). Choose it independent of n,L,M. All local frames unitary and respect chirality. On the enlarged chart use anti-Hermitian matrix connection form A_c so continuum Dirac D_c=Σγ_μ(∂_μ+A_{c,μ}); physical Hermitian convention A_c=−i ad A. Transport from x+r/n to x along any coordinate order has expansion

 U_r(x)=1+n^-1 Σr_μ A_{c,μ}(x)+ O(n^-2 (1+|r|)^2 e^{C|r|/n})

whenever the path stays in this chart. Sign is plus because transported sample u(x+r/n) obeys first variation +∇. The bound follows from the ordered integral equation and Taylor A_c on the path. A path from a smaller chart leaving the margin has |r|≥c n; its kernel cost exp(−c'n) includes the spin/color transitions without any global frame assumption. Thus the order-averaged paths have the same first term and uniform weighted error. On chart-supported lattice section w, define lattice shifts T_r w(x)=w(x+r/n) in local frame extended by zero outside the chart. Nearest differences ∇lat include all four directions. The genuine first-order operator comparison on the inner enlarged chart is

 2n D_n w = 2n Σ_r K_M(r) T_r w + (Σγ_μ A_{c,μ})_n w + E_n(w),
 ||E_n(w)||₂ ≤ C (n^-1 ||w||₂+||∇lat w||₂)+C_L n^-1||w||₂.     (A)

Here _n means sampling of the smooth matrix at sites. For the first-order connection term replace T_r w by w; use ||T_r w−w||₂≤|r|_1||∇lat w||₂ and the second path moment. All long paths use the true exp-tail. The O_L(n^-2) matrix difference above is estimated in norm, not assumed local. Likewise for a smooth scalar cutoff χ whose enlarged support lies in a chart,

 [2n D_n,χ_n]u = (Σγ_μ∂_μχ)_n u + E_{χ,n}(u),
 ||E_{χ,n}(u)||₂≤ C n^-1||u||₂+C||∇lat(~χ_n u)||₂+C_L n^-1||u||₂.     (B)

Use the product difference χ(x+r/n)−χ(x)=n^-1 r·∇χ + O(|r|²/n²), actual smooth U_r as above, and a cutoff ~χ=1 on a fixed larger margin to make the derivative bound local. Expand the smooth transported symbol and its kernel, not the actual gauge perturbation. The remaining long paths and stationary operator error are bounded as in (A). All chart statements are either restricted to a fixed interior margin or multiplied by a supporting cutoff; no equality of incompatible charts outside margins.

We retain the directly proved discrete gradient estimate Band (4), from free symbol lower bound and commuting cutoffs/transport:

 ||∇lat(χ_n u)||₂ ≤ C(||D_n u||₂+n^-1||u||₂),                        (C)

for every fixed chart cutoff with a larger margin. Its constant can be chosen from the uniform free symbol/path moments and the fixed smooth bundle atlas independently of L after the delay absorbing C_L n^-2. This did not use compactness or spectral convergence. We require it only for finitely many predetermined enlarged cutoffs.

## 2. Covariant mollified interpolation, with a quantitative norm comparison

For a lattice section u with counting L² norm, let E_n u be the step section on the continuum unit torus: on each grid cell transport the vertex value along a fixed short smooth radial path to the continuum point, multiply by n². The cell volume is n^-4, transport unitary, hence ||E_nu||_{L²}=||u||₂ exactly; cell seams measure zero. In chart frame let E_n^i w instead be the ordinary constant step embedding of a chart-supported w extended by zero to R⁴. Within the chart the two embeddings differ by O(n^-1)||w||₂ by smooth connection and short transport. Their support margin can be fixed independent of n.

Choose a smooth nonnegative radial convolution mollifier ρ of mass one, compactly supported in unit ball in R⁴; ρ_ell=ell^-4 ρ(x/ell), ell=n^-1/4. For n large its support fits every larger chart margin. Define the global linear map

 I_n u = Σ_i χ_i (ρ_ell * E_n^i(χ_{i,n} u))

in the chart bundle frames, then sum as sections on the torus. Here χ_{i,n} sampled at the vertex. The functions in the sum are smooth and have compact support in the larger chart. Multiplication by χ_i makes each a global section. All operations preserve Weyl chirality. Finite number of charts and L¹ convolution give ||I_n v||_{L²}≤C||v||₂ for all v, independently of n,M,L.

Explicit approximation for low-energy u uses only translations of step functions. If w is a zero-extended chart lattice array, then for any continuum displacement h, split each coordinate shift into integer mesh steps plus a fractional mesh step. Integer shifts telescope with norm bound |k|·||∇lat w||₂. A fractional displacement across one layer of cells has L² difference at most ||∇lat w||₂ (square weighted by the fractional thickness ≤1). Therefore

 ||(E_n^i w)(·+h)−E_n^i w||_{L²}≤C(n|h|+1)||∇lat w||₂.

Integrate ρ_ell(h), giving ||ρ_ell*E_n^i w−E_n^i w||≤C(n ell+1)||∇lat w||. For a low-energy u with n||D_nu||≤c_0||u|| for a fixed c_0, (C) gives each chart cutoff w=χ_{i,n}u gradient ≤C/n||u||. Also E_n^i(χ_{i,n}u) differs from χ_i E_nu in chart frame by O(n^-1)||u|| (smooth cutoff and unitary connection). Summing with χ_i and using Σχ_i²=1 yields

 ||I_n u−E_nu||≤C(ell+n^-1)||u||,    ||I_nu||≥(1−C(ell+n^-1))||u||.       (D)

No compactness/Rellich theorem, no subsequence of u. Constants may depend on fixed c_0 and atlas; all uniform in M and n after delay for L.

## 3. Compare the continuum first derivative to the native operator

For a chart w=χ_{i,n}u and f=ρ_ell*E_n^i w, translations of the step embedding commute exactly with lattice shifts and convolution (with zero-extension on the coordinate chart), a.e. across ordinary cell boundaries. The free moment identities and integral Taylor formula on R⁴ give

 ||2n Σ_r K_M(r) f(·+r/n)−Σγ_μ∂_μ f||₂
       ≤ C n^-1 ||∂² f||₂ ≤ C n^-1 ell^-2||w||₂.

The first inequality uses ΣK=0, first moment γ/2, and second absolute moment; bound translations in L² and integrate the second derivative remainder. The second uses the convolution L¹ norm of ∂²ρ_ell. This estimate is uniform in M. For the gauge part, A_c is smooth bounded and Lipschitz on the chart, extend smoothly across the unused larger margin for this calculation. Then

 ||A_c f−ρ_ell* E_n^i((A_c)_n w)||₂≤ C(ell+n^-1)||w||₂,

by the ∥A_c(x)−A_c(y)∥≤C|x−y| commutator under the convolution and step-cell distance. Apply (A) and (C) for w to obtain, on the fixed supported chart,

 || D_c f−ρ_ell* E_n^i(2n D_n w)||₂
      ≤ C(n^-1 ell^-2+ell+n^-1)||u||+C_L n^-1||u||.                   (E)

Strictly the second term restricts D_n w to the enlarged chart and extends by zero. Since w has a fixed support margin and χ_i multiplies the output, this restriction is harmless; all discarded local transport tails are exp(−c n) and the stationary difference is already in the op-norm term. Thus no claim that D_n preserves a chart support.

Expand D_c I_nu with the outer cutoff product rule, and substitute (E). In the remaining expression write

 2n D_n(χ_{i,n}u)=χ_{i,n}(2n D_nu)+[2n D_n,χ_{i,n}]u.

The first term summed with χ_i is exactly 2n I_n(D_nu). By (B)–(C) the commutator is (γ·dχ_i)_n u plus O(C_L/n)||u||. The two resulting principal terms, from inner and outer cutoff derivatives, differ respectively from χ_i (γ·dχ_i)E_nu by O(ell+n^-1)||u||, using the step smearing estimate of (D) on the fixed derivative cutoff as well (enlarge the finite atlas once). Their sum over i is identically zero because 2Σχ_i dχ_i=d(Σχ_i²)=0, in each chart frame the tensors are scalar Clifford multiples and glue covariantly. Thus

 ||D_c I_nu−2n I_n(D_nu)||≤
       C(n^-1 ell^-2+ell+n^-1)||u||+C_L n^-1||u||.                  (F)

For ell=n^-1/4 the first parenthesis tends to zero (n^-1/2+n^-1/4+n^-1). This is the exact quantitative alternative needed. Every use of small gradient was (C) for low-energy u with fixed bound c_0 and finite cutoffs. No convergence of the background field as n varies beyond the actual terminal chord patch, no pointwise bound on arbitrary coarse q, and no fake uniform derivative on rough link perturbations.

## 4. Finite-dimensional low singular count

Let E=ker D_c be continuum four-plus space and continuum gap γ>0 on E^⊥, as proved by actual Landau/Schur construction. For minus spin u with ||D_nu||≤c/n||u|| choose c>0 fixed sufficiently small (2C c<γ/4, using global ||I_n||≤C). Then I_nu is minus, hence perpendicular E, and (F),(D) imply γ(1−o(1))||u||≤||D_c I_nu||≤(2C c+o(1))||u||, contradiction unless u=0 for large n. Thus native minus singular bound ≥c/n.

If a five-dimensional complex subspace of all lattice spin satisfied ||D_nu||≤c/n||u|| for every u there, the map P_E I_n from it to E has nonzero kernel by elementary rank-nullity. Choose u in that kernel; exactly the same contradiction proves a lower bound c/n for the fifth singular value (minmax for finite Hermitian D_n^*D_n). No extraction of convergent u_n or spectral convergence theorem invoked.

On the other side Band (3) directly tests the four smooth continuum E basis sections with sampled values J_n v=n^-2v(site/n). The moment expansion for smooth samples gives ||D_n J_n v||≤C_L n^-2||v|| uniformly on this fixed finite subspace; their Gram tends to identity by elementary Riemann sums. Thus four independent PLUS trials below c/n at large n. For D_n=P_+F+P_-(1−F), exact algebra D_n normal and D_nD_n^* blocks P_+FP_+, P_-(1−F)P_-; an eigenvalue c_eig²∈(0,1) in plus is paired on minus by P_- F u≠0, since its norm²=c_eig²(1−c_eig²)||u||². Minus gap excludes all positive small values; hence exactly four PLUS singular values are precisely zero, no minus zero. This is original Band (5), now obtained quantitatively without Rellich transport compactness.

## 5. Remaining inverse and finite occupied graph (original Band §4–5)

After this conclusion all original finite inverse formulas remain. On E_n^⊥, (C)+c/n low singular gap and discrete point Sobolev from Fourier

 ||χ_n u||_∞≤(∫_{BZ} |p̂|^-2 dp/(2π)^4)^{1/2} ||∇lat χ_n u||₂

give ||u||∞≤C||D_nu||₂. In dimension4 the integral finite by |p̂|∼|p| near zero; a finite chart cover yields global constant independent of n,M (and L after usual delay). Applying to (1−P_{E_n}) J_n v gives ||u||₂=O_L(n^-1), ||u||∞=O_L(n^-2). Riemann Gram orthonormal correction produces E_n paired basis with ℓ² error O_L/n and sup O_L n^-2. Exactly the pointwise kernel factor used in Pair. Free symbol comparison already has adjoint bound; D_n normal and exact projection graph algebra imply reduced inverse X has row/column ℓ² norm bounded by the point estimate via duality; no 1/n^-1 bound on every matrix element used. All constants can be fixed before letter weight h because the continuum reference gap/atlas are fixed and the symbol moments uniform; enlarge n after L.

The finite graph construction (Band(9),(10)) is entirely algebraic once the rank and inverse estimates hold. P_+:(1+C_0)ranH→plus⊖E_n bijective with singular values ≥c/n, quaternionic matrix in paired frames ⇒ determinant A(U)>0 and ≥(c/n)^(6n^4−4). Graph X into minus, T=∧(1+X), TΩ_(plus⊖E_n) gives normalized occupied ket, left plus wedge fixed. Exact exterior conjugation of creators/removers by 1−X / 1+X^*. Each E_n creation has sup weight C_L n^-2, all other slot norms bounded C_*. Every nonzero matrix element filling plus must create at least four E_n components (removals cannot supply missing occupation), so expansion by choice of subset gives n^-8 per entire fixed word and (2+2C_*)^{word length} factor, not division by any singular vacuum. This retains the same denominator-free Pair estimate. A separate finite Lean exterior proof is needed; nothing here asserts it already compiled.

Conclusion: conditional on original native uniform kernel strip/path-swap and stationary assumptions, this supplies direct quantitative smooth reference→actual D_F four-mode bound using mollifiers, finite rank-nullity, commutator and Taylor/Plancherel. The continuum spectral input is the explicit Landau–Schur gap, not mass gap of the interacting theory. Both the asymptotic compactness of discrete Dirac eigenvectors and AS/UC on its reference have been eliminated. The global integration, rank congruence where used on the WHOLE admitted gauge family, and common A/P coefficient transfer remain separately required. No full ξ/Lean or score claim.

Signed /root/947_breaking_local.
## 6. Further finite simplification: no singular eigenvalue decomposition or minmax required

Use the quantitative minus gap already proved, δ=c/n. Since D_n normal and for w in minus D_n^*w=(1−F)w, the gap implies ||(1−F)w||≥δ||w||. Orthogonal projection then gives ||F P_-||≤sqrt(1−δ²), and by adjoint the same bound on P_-F. Define A=P_+ restricted to ranF. For v∈ranF,

 ||A v||²=||v||²−||P_-v||²≥δ²||v||².

It is injective, with range R in plus; plus orthogonal complement R^⊥ is ker F∩plus by the adjoint identity. A inverse on R has norm≤δ^-1. For u∈R choose v=A^-1u. Then ||u||²=⟨u,Av⟩=⟨Fu,v⟩ gives ||Fu||≥δ||u||. Normality again gives ||D_nu||=||Fu|| for plus u. Thus the entire plus kernel complement has gap δ, directly from projection and adjoint norm algebra. The four-dimensional sampled smooth PLUS trial space has ||D_nu||=O_L(n^-2)||u||, so if its orthogonal projection onto E_n=kerF∩plus had target dimension<4, some nonzero trial lies in R, contradiction. Hence dim E_n≥4. If dim E_n≥5, the quantitative continuum interpolation I_n followed by P_E has nonzero kernel on a five-dimensional subspace of E_n, contradicting the continuum complement gap by (F),(D). So dim E_n=4 exactly; minus has none. This proof avoids finite spectral theorem as well as continuum compactness. It simultaneously proves Band (5) and the inverse norm of the plus projection needed in the occupied graph.

The inverse point estimates (Band (8)) can likewise be stated without functional-calculus square roots. For X=P_- A^-1:R→minus, the graph projection on R⊕minus is
 F=[B, B X*; X B, X B X*], B=(1+X*X)^-1,
 and C=P_-(1−F)P_-=(1+XX*)^-1 by block multiplication. For r∈R, ||D_n r||²=⟨r,B r⟩, and similarly on minus with C. The discrete point estimate bounds |⟨e,r⟩|≤C_0 sqrt(⟨r,Br⟩) for each unit site coordinate e, with e projected to R. Test r=B^-1e: ⟨e,B^-1e⟩≤C_0 sqrt(⟨e,B^-1e⟩), hence ⟨e,B^-1e⟩≤C_0². Since B^-1=1+X*X, this gives ||X e||≤C_0; same C inverse test gives ||X*e||≤C_0 on minus. For a full coordinate e use orthogonal projection on R or minus; for plus e the point test on r∈R is identical to original e test, so no loss from E_n projection. This is an exact finite proof requiring only positive quadratic forms and actual inverse, no square root of B. Signed clarification.
