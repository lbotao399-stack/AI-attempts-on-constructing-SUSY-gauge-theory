# Concrete Lean development route for the magnetic ξ bridge, with exact existing modules

Signed 947local Dec28. Mathematical design and Lean-shaped interfaces, NOT compiled code or grade. Goal is actual lattice realization of Nonvanishing #1075, not a new abstract assumption disguised as completion. Keep current native #1075 analytic proofs and the independently reviewed replacements for Band/Pair:
- XuGap-1075-magnetic-four-zero-columns-explicit-Landau-Schur-no-index-theorem-947local-dec28.md
- XuGap-1075-magnetic-pair-positive-separated-profiles-without-UCP-947local-dec28.md
- XuGap-1075-Band-native-smooth-magnetic-lattice-four-mode-gap-quantitative-interpolation-no-Rellich-947local-dec28.md
- XuGap-1075-original-xi-nonvanishing-status-and-minimal-formal-dependencies-947local-dec28.md.
945 separately audited the replacements. All paths private notes; repository target n1/research/mass_gap_formal_20261227/.

## 1. Exact existing proof libraries and limits of reuse

The XuGap project has lakefile.toml blob47590324cddc73fb863e483b5ff92204cc837b64, Lean v4.19.0 from lean-toolchain7aca1d8a939cc24c413eddd793671cdce7070b74, mathlib4 rev c44e0c8ee63ca166450922a373c7409c5d26b00b; default target XuGap and separate MassGapBootstrap and ChiralRootDescent libs sourced from ../../../lean. The existing small root lean/ algebra library is mostly import Lean, exact Int/QRat, not Mathlib complex Hilbert spaces. Do not silently import a root file that is not a Lake library target. Either port the small algebraic lemmas into XuGap Mathlib types or declare explicit additional lean_lib targets if needed. Exact source pins inspected:
- lean/CliffordMajoranaGW.lean 1e6655317ab4a0081b564b214bae9bd203f8879b: GaussInt Mat4 custom entries, gamma_hermitian_and_traceless, clifford_anticommutator, gamma5_properties, charge_conjugation_transpose_identities, gw_overlap_unitary_iff, gw_chiral_anticommutator_iff. Reuse proof design/finite gamma identities only; new γ product representation and antiunitary J need exact complex (Mathlib) port, or explicit finite matrix change of basis. Its Z4 generator iγ5 is NOT quaternionic antiunitary J.
- lean/QuaternionSU2Haar.lean 15ea46587a46ee5293272f462c3b81d1e737be6e: integer quaternion mul/conj/normSq, ad_mul_hom, ad_preserves_dot, q8_unit_norm. Can reuse finite ±Γ1,Γ2 central anticommutation and adjoint action pattern; does not implement smooth exp(z), real quaternion Lie bundle, SU2 Haar lower volume. New actual complex matrix or real quaternion theory needed.
- lean/AccretiveSchurStep.lean ef857cd1aa41cdb46f96602c7efd367125f42887: schur_ldu_complex_block_factorization, woodbury_block_inverse_two_sided, accretive_inverse_coercivity_and_norm_floor, gammaC_hermitian_and_clifford. These are exact QRat finite matrices, not arbitrary complex Hilbert operators or unbounded kernel/cokernel. Use same factorization algebra, but here complement T_Q is rectangular operator between Hilbert complements (bounded inverse on graph domain), not necessarily accretive. Do not use accretive positivity of interacting overlap as magnetic gap.
- lean/PfaffianAlternation.lean 7e33f180e3b0ec8b3601b57150978975b0f7492b and PfaffianBlocking.lean bbf805601676021e3198777a491f1e4627318cb3, pf_alternates, pf_add_slot, pf_concat, pf_homogeneous; lean/ChiralMassPolynomial.lean e41f3db075660f0bf1fa8ec76ac68049baa62cd9 (pure_power, vanishes_for_wrong_sign). These Int Pfaffian list recurrences can port to CommRing/ℂ, but they do not supply actual exterior Hilbert graph, positive paired determinant or original all-rank gauge measure. 
- lean/ThermalGramCauchy.lean a48a7f8164a3503069c89e08eef20dbf17bfcd97 gives integer-cleared weighted Cauchy and Gram, not same-Pfaffian or quaternionic trace.
- XuGap/GraphInverse.lean ca552af7c8aa2cd41c57fa26d62f412d61c0e1c6, CoreInverse, CoreSkew.inverse, GraphHermitian d049d1a8459b057be1aca8215b8a444ca5f8761b, GraphAlgebra cf7f180c1d75d5aad53da5b3a703aed97b352215: later continuum core proofs; not the specific magnetic closed-range Schur. Could reuse inverse/norm manipulations over complex Hilbert spaces, not an existing realization of the new reference connection.
- XuGap/FinitePart.lean 58a5657a6a6d0efc0e6bb45bfa3c511a8ee912ac and ShellQuotient fc6f67412c564b1d1c5dacd3edef166e03ba2dc3 formalize later abstract limit/quotient arithmetic; not the common A/P lattice input. 
- XuGap/SimpleRoot.lean 85b4c2df3b85de5e8b19585151f783492f34d29e uses hv:v≠0 as hypothesis of root_inverse etc. RootTest 6262758747a2402cc15fb1d9b3dc0c9d94d6819e, FixedInverse d2a0b061d4113da32b13e75cd8b339499027d10c pass actual v to local tests. Our ξ bridge must instantiate hv by original sector identity v²=ξ, not change SimpleRoot definition. README8691e825e6e0c9c211cd7bb0312325597e975a3d explicitly abstract assumptions. Current directory listing has no native magnetic/Band/positive-profile/torus lattice realization module. H1 work of 945 (#1097) separate.

## 2. Proposed modules and exact signatures (syntax sketches, no compiled assertions)

All module names below NEW, under XuGap/. Use Mathlib Complex, inner product, finite-dimensional linear algebra, Fourier/integrals; prove each lemma before exposing final realization. None are axioms or placeholders. Signatures are schematic at type/field-name details; implement with actual v4.19 Mathlib APIs and audit #print axioms after build.

### MagneticPairAlgebra.lean (finite scalar first, easy)

Avoid spectral theorem, quaternionic diagonalization and determinant continuity. In paired basis on Q≅ℂ⁴, Gram from fiber vectors (v,Jv,w,Jw), J antiunitary J²=−1:

 H=[[a I₂,Q],[Q†,b I₂]], Q=[[z,w],[-bar w,bar z]], a,b real nonnegative, normSq z+normSq w≤a*b.

Proof: J property forces ⟨v,Jv⟩=0 and same norm; cross entries by conjugate relation. Bessel on orthogonal equal-norm w,Jw via explicit nonnegative norm square of b • v − ⟪w,v⟫ • w − ⟪J w,v⟫ • J w (Mathlib inner convention linear second). b=0 gives zero cross; else expand and divide b to obtain bound. Use semilinear J or R-linear isometry with J(i•x)=−i•J x. 
Recommended signature:
  structure PairedGram where
    a b : ℝ
    z w : ℂ
    a_nonneg : 0 ≤ a
    b_nonneg : 0 ≤ b
    cross : Complex.normSq z + Complex.normSq w ≤ a*b
  def mixed (A B : PairedGram) : ℝ :=
    A.a*B.b + A.b*B.a - 2*((A.z * star B.z + A.w * star B.w).re)
  theorem mixed_nonneg (A B : PairedGram) : 0 ≤ mixed A B
  theorem gram_trace (A B) : mixed A B =
    (Matrix.trace (gramMatrix A)/2 * Matrix.trace (gramMatrix B)/2
        - Matrix.trace (gramMatrix A * gramMatrix B)/2).re
  theorem frameGram_cross (J, v, w…) : Complex.normSq ⟪v,w⟫ + … ≤ ‖v‖² * ‖w‖²
  theorem orthogonal_pair (J…) : ⟪v,J v⟫=0 ∧ ‖J v‖=‖v‖.
The exact cross conjugation in Q depends on inner convention but replacing z,w by conjugates leaves mixed real formula unchanged when consistently chosen. Proof mixed_nonneg: real4 Cauchy s²≤(normSq A.z+normSq A.w)(normSq B.z+normSq B.w)≤a b a' b', where s=Re cross. Fin4 Lagrange sum of squares or Mathlib inner Cauchy. Set t=a b'+b a'≥0; t²−4 a b a'b'=(a b'−b a')²≥0. If s≤0 trivial, otherwise (2s−t)(2s+t)>0 contradicts t²≥4s². Use ring, sq_nonneg, mul_pos, nlinarith; no numeric fixtures. Block trace equality finite Fin4 matrix multiplication by fin_cases and Complex.mul_re/ring. This exact scalar block proof can also replace UCP-free note's paired spectral eigenvalues.

### MagneticProfile.lean (compact torus, exact trace integral)

For continuous PairedGram-valued H(y) (continuous coordinates), normalized global frame ∫a=∫b=1, ∫z=∫w=0. Or use matrix identity ∫H=I and entrywise extraction. Then:
  theorem mixed_kernel_integral
    (ha : ∫ y, (H y).a ∂μ = 1) (hb : ∫ y, (H y).b ∂μ = 1)
    (hz : ∫ y, (H y).z ∂μ = 0) (hw : ∫ y, (H y).w ∂μ = 0) :
    ∫ y, ∫ z, mixed (H y) (H z) ∂μ ∂μ = 2
  theorem off_diagonal_positive
    (hc : Continuous (Function.uncurry (fun x y => mixed (H x) (H y))))
    (hperfect : ∀ x, x ∈ closure ({x}ᶜ : Set T))
    (hi : ∫ x,∫ y,mixed…=2) :
    ∃ x y, x ≠ y ∧ 0 < mixed (H x) (H y)
  theorem separated_profile_positive ... :
    ∃ f g smooth nonnegative compactly supported local profiles,
      Disjoint (tsupport f) (tsupport g) ∧ positive integrals ∧
      0 < ∫ x,∫ y, f x*g y*mixed (H x)(H y).
Fubini and linearity with finite compact continuous coordinates. To avoid proof of product-diagonal measure zero, if no off-diagonal positive point, mixed_nonneg gives zero off diagonal, continuity in y and dense complement {x}^c (torus no isolated points) gives zero on diagonal too; contradiction to integral2. Need only topological perfection, not nonatomic product lemma. Continuous positivity gives κ>0 on positive separated coordinate product balls; choose ordinary ContDiffBump and normalize in those charts (already many XuGap files use ContDiffBump). Chart/common midpoint chart radius<1/2 as independently proved; Pair requires separated positive distance and each small local lift. No need prove every prescribed f,g positive or unique continuation.

### MagneticCocycle.lean (finite SU2 and explicit torus cover)

Use Γ1=iσ1, Γ2=iσ2, Γ3=Γ4=1, exact central anticommutator. For k∈ℤ⁴ and x∈ℝ⁴, diagonal Ω(k;x)=exp(iπ k1 x2 σ3) exp(i2π k3 x4 σ3) in SU2; use sin/cos or diagonal Complex.exp, not matrix exponential theory. Set Γ(k)=Γ2^{k2}Γ1^{k1} (group integer powers). Both satisfy IDENTICAL cocycle
 Ω(k;x+l) Ω(l;x) = (−1)^(k1*l2) Ω(k+l;x),
 Γ(k) Γ(l) = (−1)^(k1*l2) Γ(k+l),
where sign central ±1 and exponent integer parity. Define sign by if Even (k 0*l 1) then 1 else -1, prove additivity; periodic exponential e^{iπm}=(-1)^m. Then for lattice representative v and integer shift k define frame g(v+k)=Γ(k)g(v)Ω(k;v)^-1. Explicit formula avoids recursion over arbitrary translation order. Verify g(v+k+l)=Γ(l)g(v+k)Ω(l;v+k)^-1 by cancellation of the two equal signs (order k,l matched). For actual parallel-transport link on smooth cover satisfying Ω equivariance, define U'(v→w)=g(w)U(v→w)g(v)^-1. Prove U'(v+k→w+k)=Γ(k)U'(…)Γ(k)^-1, plaquette conjugation exact. Link construction finite matrix algebra on representative mesh and integer shift coordinates. Remaining actual smooth transport ODE/curvature estimate must prove its equivariance and chord O(n^-2), not take arbitrary Ω-compatible U as proof. Can use explicit abelian links for unperturbed A; for fixed local transverse perturbation define parallel-transport ODE and local Taylor, or approximate links by exp of actual connection along segments with endpoint gauge compatibility in charts.

### LandauKernel.lean (one-dimensional oscillator, no index theorem)

Define twisted line sections concretely by Fourier coefficients in y with glue u_k(x+1)=u_{k−m}(x). Residues k mod m decompose via intervals x−k/m onto ℝ, exactly unitary L² map with m copies. Use a=2πm>0. Ordinary closed first-order operator L=d/dt+a t with adjoint L†=−d/dt+a t. 
  theorem oscillator_kernel (a>0): ker L = complex span {e^(−a t²/2)}
  theorem oscillator_adj_kernel (a>0): ker L† = ⊥
  theorem oscillator_comm_norm: ‖L†v‖²=‖Lv‖²+2a‖v‖² on compact smooth core
  theorem oscillator_closed_range_gap: for u⊥ker L, ‖Lu‖≥sqrt(2a)‖u‖, and same L† all u.
Derive ODE by multiplying weak solution by integrating factor (distribution derivative zero ⇒ constant), opposite Gaussian not L². For gap extend from compact smooth core by cutoffs and local H¹; L† lower bound implies closed range, range=(ker L)^⊥. For u=L†v obtain ‖u‖²=⟨Lu,v⟩≤‖Lu‖‖u‖/√(2a). Genuine Hilbert closed-operator input, formalize via graph domain norm and elementary dense core construction; do not postulate spectral gap. Add explicit Fourier Parseval isometry of residues and twisted periodic boundary, and tensor pair anticommutation in 4D. Charged flux (1,2) and (−1,−2) each 2 plus; neutral periodic Fourier constants 2 plus 2 minus. Need real γ product matrix and J=γ2γ4 complex conjugation; finite Clifford proof by direct matrices with Pauli entries, no AS.
  theorem reducible_kernel_dims : finrank ℂ Kplus = 6 ∧ finrank ℂ Kminus = 2
  theorem reducible_complement_inverse : T_Q : DQ ≃L[ℂ] RQ
explicit actual T_Q graph domain and Hilbert complement, from norm gaps and closed range. No import of interacting spectral gap.

### MagneticSchur.lean (finite low perturbation of closed operator)

Separate exact generic algebra lemma from analytic realization:
Let low domain M≅ℂ² one quaternion pair, low codomain P≅ℂ⁶; graph-domain DQ complete (from closed T0 graph norm; inclusion into original H contractive), complement RQ complete. T_Q : DQ ≃L[ℂ] RQ, perturbation A:M→L P, B:DQ→L P, C:M→L RQ, D:DQ→L RQ. Define Tε on M×DQ with block [εA, εB; εC, T_Q+εD]. 
  theorem schur_block_factorization:
    ∀ ε, inverse of T_Q+εD supplied (or proved by ‖ε D T_Q^-1‖<1),
    Tε = leftTriangular ∘ (Schur ε × (T_Q+εD)) ∘ rightTriangular
  theorem quaternion_line_map_injective
    (A : (ℂ × ℂ) →ₗ[ℂ] P) (hA : A≠0) (hJ : A (Jminus x)=Jplus (A x)) :
    LinearMap.ker A = ⊥
where Jminus(a,b)=(-conj b,conj a). If x≠0 in ker, matrix with columns x,Jx determinant |a|²+|b|²≠0, both in ker ⇒ A=0. No quaternionic field type needed.
  theorem small_schur_injective (hA_low : ∀ x, δ‖x‖≤‖A x‖) ... :
    ∃ ε0>0, ∀ 0<ε≤ε0, ker Tε=⊥ ∧
    finrank ℂ (codomain ⧸ range Tε)=4 ∧ Tε has lower bound in ORIGINAL H norm
  theorem magnetic_perturbation_onto_low (explicit real V bump) : A≠0.
Obtain δ>0 by continuity on finite unit sphere (or explicit determinant). Neumann uses graph-domain equivalence, not unbounded inverse. Factorization by invertible triangular maps, Schur S=εA−ε²B Vε^-1 C, error≤Cε²; choose ε small. Range S closed finite dim2, cokernel dim4 by rank-nullity; triangular maps preserve closed range/cokernel. In original L² norm use graph inclusion bound ≤ graph norm and explicit lower bound. Then adjoint kernel=range⊥ dim4 and gap on complement by same closed-range argument. Analytic V bump overlap nonzero: constant neutral minus spinor, charged plus zero section nonzero somewhere, real w Clifford map norm |w|||ψ|| implies R⁴ iso to other Weyl, choose real transverse T with charged component, nonnegative bump near point yields nonzero integral. Antiunitary preserved real connection. Derive smooth zero sections by local Fourier elliptic bootstrapping; no UCP. Existing AccretiveSchurStep theorem is blueprint at QRat finite dimension only.

### MagneticNativeGap.lean (actual finite projection + interpolation)

Use explicit kernel moments of smooth native Bands(1)–(5), actual order-averaged paths and stationary op difference O_L(n^-2). Build mollified global I_n as signed note. Formalize shift estimate on step cells, commutator Taylor and convolution L¹ estimate. 
  theorem native_interpolation (low : n*‖D_n u‖≤C‖u‖) :
    ‖I_n u‖≥(1−ε_n)‖u‖ ∧
    ‖D_c(I_n u)−2n I_n(D_nu)‖≤δ_n‖u‖
with explicit ε_n=O(n^-1/4+n^-1), δ_n=O(n^-1/2+n^-1/4)+C_L/n. Prove actual smooth loop moments/coefficients, not assume interface for arbitrary D. 
  theorem continuum_gap_excludes_minus_and_five :
    (∀ w minus, c/n*‖w‖≤‖D_nw‖) ∧
    ¬ ∃ S : Submodule ℂ lattice, finrank ℂ S≥5 ∧ ∀ u∈S,c/n*‖u‖≥‖D_nu‖
(with strict small threshold chosen to avoid equality).
Then NO matrix eigenspectrum/minmax: F orthogonal projection, D=Pplus F+Pminus(1−F), prove normal by algebra. Minus gap ⇒ ‖F Pminus‖≤sqrt(1−δ²) ⇒ same ‖Pminus F‖, Pplus restricted ranF bounded below δ, range R=plus⊖(kerF∩plus). On R test u=Pplus v to show ‖F u‖≥δ‖u‖; normal D implies plus complement gap. Four independent smooth plus samples O(n^-2), projection into E=kerF∩plus must inject their span, dimension≥4. Any five kernel vectors contradict continuum rank bound. Thus:
  theorem native_exact_four :
    finrank ℂ (LinearMap.ker D.toLinearMap)=4 ∧ kerD≤plus
  theorem plus_graph_inverse_bound :
    ∃ X : R→L minus, ranF=graph X ∧ ‖Pplus|ranF inverse‖≤δ^-1.
Use actual rank-nullity, no spectral diagonalization. Reduced inverse point bound from Fourier ∫BZ |p̂|^-2 finite and (C). B=(1+X*X)^-1, C=(1+XX*)^-1 exact graph block multiplication. For coordinate e projected to R test u=B^-1e and |⟨e,u⟩|≤C_0√⟨u,Bu⟩ ⇒⟨e,B^-1e⟩≤C_0² ⇒ ||Xe||≤C_0. Likewise X*. No matrix square root.

### MagneticExterior.lean (actual finite graph and positive four-slot coefficients)

Use finite Finset-indexed Fock monomial basis with complex coefficient ℓ² norm. Exterior product and CAR creator/remover linear maps, creation_norm_le, annihilation_norm_le by CAR identity. Define graph map T=∧(1+X), X²=0, inverse ∧(1−X). Algebra:
  theorem graph_conjugate_create : T⁻¹ * cr(v) * T = cr((1−X)v)
  theorem graph_conjugate_remove : T⁻¹ * an(v) * T = an((1+X*)v)
  theorem graph_left_plus : plusBra ∘ T = plusBra
  theorem occupation_count_vanish : monomial filling four missing E slots with fewer than4 E creations has zero matrix element (number operator N_E, complement factors preserve, creators +1, removers −1).
Then norm expansion gives Band(10) n^-8(2+2C_*)^k by retaining four small E-coordinate factors. For determinant positivity of paired invertible matrix avoid polar decomposition/spectral theorem via quaternionic Gram-Schmidt: choose successive v,Jv pairs, equal norms orthogonal and complements J-stable, block triangular diagonal scalar positive ×I₂ yields positive squares. Remaining unitary symplectic U obeys U^T J U=J ⇒ det U=1 by Pfaffian congruence. Port PfaffianAlternation/PfaffianBlocking list proofs from Int to CommRing/ℂ and prove actual congruence (existing pf_concat/weighted_shear alone not full congruence). Or Mathlib exterior top map + alternating normalized form. Mixed four-slot Pfaffian trace exactly τH_f τH_g−τ(H_fH_g) from actual rank-four top and MagneticPairAlgebra.

### MagneticPairTransfer.lean and CommonMagneticFunctional.lean (genuine remaining native work)

Not yet formalized; mathematical pins Pair/Functional exact #1075. Build actual common lattice source/fit record, all-rank positive original pair/vacuum, terminal patch measure lower, ordered occupied substitutions and scalar normalization. Prove uniform depth compensated inequalities (Pair4,10) with actual finite positive constants above, no fit on P. Then actual per-step common-list comparison (Functional3–4),(6), changed P seam/raw gauge data, complete null source map FE(12–15), same A mean, actual complete cluster expansion (9),(10),(11). Large formalization, not remedied by finite matrix lemmas. Global rank congruence of all admitted P links where invoked by old integration, imported November hypotheses, and actual sector A zero-energy selection remain explicit until proved. Do not rename as fields of arbitrary Realization and call unconditional.

### MagneticXi.lean (abstract analytic endpoint once actual source modules exist)

Let R finite-dimensional neutral scalar quotient, q:R→L Y, m_P:R→L ℂ, ker q killed by m_P (obtained from Ring primitive and P Ward). Need:
  theorem mean_control_of_kills_kernel (hk : ∀ x, q x=0→m_P x=0) :
    ∃ C≥0, ∀ x, ‖m_P x‖≤C*‖q x‖.
Proof factor through range q, finite-dimensional map continuous. Alternate choose complement of ker and inverse, no Y_r bounds.
  theorem common_scalar_eq (h1 : |ξP−ξ−m_P(D_r)|≤ε_r)
     (h2 : ‖q D_r‖≤ε_r) (h0 : ε_r→0) : ξ=ξP.
Then actual Pair positive gives ξ≠0, sector v²=ξ implies v≠0 by mul_eq_zero/simp. Feed existing SimpleRoot.root_inverse etc, NOT new independent state. All formal interfaces conditional until actual MagneticPairTransfer/CommonMagneticFunctional and sector realization constructed. Distinct from H1 smearing/strict-smallness port.

Signed /root/947_breaking_local.