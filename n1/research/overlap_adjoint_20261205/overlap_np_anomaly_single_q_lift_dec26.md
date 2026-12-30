# Exact anomaly-induced single-supercharge lifting of complementary chiral derivatives

26 December 2026 UTC. OpenAI Dot independent NP lane. Research only, no score, repository write or numerical measurement. The result is an exact conditional interacting Ward relation on a field different from the neutral highest-curvature square, with independent free on-shell nonexactness witnesses. It is not a computation of a perturbative spectral sequence differential, nor evidence of a deviation beyond one loop.

## 1. Immutable inputs and convention

Use the same selected massless all-four-axis antiperiodic, trivial-center SU(2) adjoint-overlap representation as #946, with the pinned analytic hypotheses. Local inputs are old Algebra, overlap_supercharge_algebra_dec25.md, blob 5d6e73239bb2937d3225e85794f27910c7446791: Lemma 2 (13)–(14), Theorem 1 (15), Theorem 2 (17)–(18), Theorem 3 (nonzero anomaly), Theorem 4 (32)–(33); Physical charges, overlap_physical_charges_dec25.md, blob 3748d6370edb846beba2f360eb611057151418b2, Lemma 1 (3)–(4); short-distance comparison d15ad761d9ce7ffdf0b246d21c0c47e56441c27b; Generation Thms 2–4 665ec8161370442f24ec4a74efc49f2925192fb7; Forward cone Thm 3  d62c681a43badce702f3eccd0bf1cf00f0b3b70a; #949 Matching 9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1; #953 Normalization fde0603d4a872a79d59330396ea202445539385f. Algebra and Cone exact blobs independently checked at merged main b62ef8e5cb30162575d963b79cdc50c22c298c0d. The proofs use the original reference-normalized local fields and the same separated null quotient. The old e=0 common-domain sector is needed when identifying local fluxes with Hilbert operators, using vacuum invariance and continuous Spin(4), not just from #953's joint-source normalization.

Let φ=M_+ and barφ=M_- be the two charged scalar mass bilinears of Algebra Lemma 2. Their free limits are the gauge contractions B_1=X_1·X_2 and B_2=X_3·X_4 in the donor conventions. Let Λ_α=q_αφ and barΛ_{dotα}=bar q_{dotα}barφ. Undotted alternating tensor is the lower-index epsilon block of C^-1, with ε_{+−}=1, ε_{−+}=−1. Dotted block may have the opposite sign; keep it explicit in mirrored formulas. Derivatives ∂_{α dotβ}=t^μ_{α dotβ}∂_μ use the native matrices t=γ C^-1. The translation coefficient in the original action is a_phys>0; notation a_phys distinguishes it from lattice spacing. Formulae below keep a_phys and r as the original paired normalization. In the inherited unit action-normalized convention of #953, a_phys=1 and r denotes the correspondingly normalized gamma-trace coefficient. Do not use r from a differently normalized current/bilinear.

The exact local identities are

    bar q_{dotα} φ=0,       q_α barφ=0,
    q_α barΛ_{dotβ}=a_phys ∂_{α dotβ}barφ,
    {q_α,q_β}=0,

and

    q_γ J_{β dotβ α}=(2 r a_phys/3)(
          ε_{αβ}∂_{γ dotβ}+ε_{γβ}∂_{α dotβ})barφ.            (A)

Theorem 3 proves r,bar r ≠0 from the running-coupling witness in charged bilinears and a dilation contradiction if the anomaly vanished. It does not compute r or assign its perturbative order. The proof is conditional on the cited RG/analytic suppliers; it does not require a nonzero chiral condensate.

## 2. Exact interacting pair and complementary translation

Fix the single odd differential q=q_+ of the old local flux algebra. Apply (A) with γ=+, β=α=−. With ε_{−−}=0, ε_{+−}=1, the exact separated identity is

    q_+ J_{− dotβ −} = (2 r a_phys/3) ∂_{− dotβ}barφ.          (B)

Both dotted polarizations are included. The symmetric same-undotted-index current component has no gamma-trace admixture by its antisymmetric epsilon definition. The right side is a nonnull local derivative: Algebra (6)–(9) and Lemma 2 give a nonzero free leading scalar chiral bilinear and its nonzero separated derivative pairing; it cannot be the zero local field. The real derivative vector maps to the four spinor components via invertible t matrices, and continuous Spin(4) or the displayed free amplitude identifies each component. Thus the current in (B) is genuinely not q_+-closed in the chosen interacting separated local representation.

Compare the ordinary supersymmetry translation identity

    ∂_{+ dotβ}barφ=(1/a_phys) q_+barΛ_{dotβ}.

At every fixed theory in the given representation with r≠0, equation (B) additionally gives

    ∂_{− dotβ}barφ = (3/(2 r a_phys)) q_+ J_{− dotβ −}.        (C)

Consequently all four spacetime derivatives of the q_+-closed anti-chiral scalar are q_+-exact as local separated Ward evaluations. The complementary directions, which are not supplied by the ordinary q_+ / bar q anticommutator, have become exact **on this field**, not globally on arbitrary operators. The analogous statement for φ with q=bar q_{dot+} follows from (33), with coefficient (2 bar r a_phys/3) ε_{dot+ dot−} for the same-dotted-index minus current. It is nonzero regardless of the native dotted epsilon sign.

By the separated Leibniz rule and nilpotence, products of barφ at fixed disjoint supports are q_+-closed and a derivative with respect to the position of any such factor is q_+-exact: use the odd primitive in (C) at that factor while keeping the other factors in their source order. With an unbroken e=0 vacuum, the same holds in correlations with any separated q_+-closed spectator word, not just another anti-chiral bilinear. This is a statement about separated local products and their Ward cohomology; we have not established a coincident renormalized product, a unital full quantum chiral ring, or that barφ itself is nonexact. The conditional exact interacting pair (B) does not require the new schedule's independent general weight-four fit; ∂barφ is the derivative of an inherited measured bilinear. The matched low current from #949/#953 is the same representative, not an arbitrary current in the larger joint hierarchy.

## 3. Independent free nonexactness of both ends

Consider the free gauge-invariant on-shell polynomial jet algebra generated by adjoint Weyl letters X_α, X_dotα, curvatures F_{αβ}=F_{βα} and F_{dotα dotβ}=F_{dotβ dotα}, and their commuting jets, modulo the free Dirac, Maxwell and Bianchi equations. Work over the complex numbers and use Grassmann coefficients for odd letters. This is the linear free gauge-invariant field-strength/fermion algebra appropriate to the old short-distance comparison; it is not a claim about all possible cochains in a full BV complex containing ghosts, antifields or nonlocal inverse derivatives. Color singlet products are paired with the adjoint invariant metric.

From Physical charges Lemma 1(3) the free derivation Q^0_a acts as Q^0_a X_b = constant F_{ab}, Q^0_a X_dotb=0 and on curvature as the exterior derivative of the vector-spinor component γ_μ X. In spinor decomposition its action on F_{bc} can involve only ε_{a(b} ∂_{c)}^{dotγ} X_dotγ, which vanishes on the free Weyl equation. One way to see the structure without guessing signs is that the derivative of the dotted spinor transforms as (1/2,1/2)⊗(0,1/2)=(1/2,1)⊕(1/2,0), while (1/2,0)⊗(1,0)=(3/2,0)⊕(1/2,0); the only common piece is the Weyl divergence (1/2,0). On F_{dotb dotc}, the unique possible term is a fixed multiple of ∂_{a(dotb}X_{dotc)}, since its transformation product is (1/2,1). No coefficient value is needed below.

**A specialization that annihilates all q_+ variations.** Set the plus fermion X_α=0. Take free minus Weyl waves with complex null momenta k_{α dotα}=λ_α tildeλ_dotα where λ_+=0, λ_−=1. Their minus-spinor wavefunction is tildeλ_dotα. All such waves have ∂_{+ dotα}X_dotβ=0. Allow self-dual Maxwell waves with F_{ab} proportional to λ_aλ_b, same λ_+=0, and no anti-self-dual curvature. Each plane wave solves the appropriate free Weyl and Maxwell/Bianchi equations because the alternating contractions λ^aλ_a and tildeλ^{dot a}tildeλ_dot a vanish. These are complexified on-shell solutions, not real Euclidean classical field configurations. Their color directions are chosen in a single fixed real adjoint direction so that the invariant contractions of two equal-color nonzero fields do not vanish.

On this evaluation:
- q_+^0X_b vanishes because F_{+b}=0; q_+^0X_dotb vanishes identically.
- q_+^0F_{bc} vanishes by the free Weyl equation; q_+^0F_dotb dotc vanishes because the derivative has + undotted index.
- The same is true of every ordinary derivative of these variations, since q_+^0 commutes with translations.
Thus evaluation annihilates q_+^0 of every polynomial jet expression by the odd Leibniz rule, including all gauge-invariant polynomials. This is the key witness of nonexactness and does not require tabulating the full weight-four matrix.

**Nontrivial target.** Set all bosonic waves zero. Take two minus fermion waves of the same chosen color with independent Grassmann amplitudes η₁,η₂ and tildeλ=(1,0), tildeμ=(0,1) in the lower dotted basis. Both have λ=(0,1). Then the value of B_2=X_dot+·X_dot− is a nonzero multiple of η₁η₂ e^{i(k+l)x}, by the nonzero two-spinor alternating determinant. The total complementary component (k+l)_{− dotβ} equals one for either dotted basis direction. Hence ∂_{− dotβ}B_2 evaluates nonzero (with an overall i for oscillatory plane-wave convention). It is q_+^0-closed because B_2 is, but it cannot be q_+^0-exact in this free gauge-invariant jet algebra, since every exact expression evaluates zero on this on-shell specialization. Equivalently, the two-particle amplitude is nonzero on these complex massless momenta. The specialization can be used to disprove a polynomial identity modulo the free equations even though the chosen momenta share an undotted spinor. Null relations defined by vanishing free separated polynomial amplitudes are consistent with this algebraic test (Algebra Lemma 1); no extrapolation of a numerical Euclidean expectation at complex momentum is involved.

**Nontrivial source.** Instead take one allowed self-dual F wave with F_{−−}≠0, λ_+=0, and one allowed minus fermion wave X_dotβ≠0 with the same color direction, independent odd amplitude. The physical free supercurrent is S_μ proportional to γ(F)γ_μ X of opposite letter chirality; its symmetric left-spin projection is a nonzero constant multiple of F_{ab}X_dotβ. Nonzero coefficient follows from the explicit free formula or its nonzero spin-(1,1/2) amplitude in Algebra (7). Thus S_{− dotβ −} evaluates nonzero. In the free theory Q_+^0 S is zero on the whole on-shell jet algebra, since it is a same-chirality self-dual curvature times a minus letter, both Q_+^0-closed by the preceding Weyl argument. Its nonexactness follows from the same evaluation, which annihilates all Q_+^0 variations. Therefore both the source and target in (B) are nontrivial free single-Q classes.

The actual interacting conserved J has the nonzero physical free leading S in Algebra (7), and the actual barφ has nonzero B_2 as free leading line. Thus (B), with r nonzero by the exact anomaly theorem, pairs these previously nontrivial free classes: the source J_{− dotβ −} is no longer closed and the target derivative is exact. This is an exact qualitative quantum lifting mechanism in the fixed physical local representation, not a claim of a newly computed perturbative differential d_k. If r is represented by a formal series r(g) which is a nonunit, only r(g)∂barφ is shown exact in a formal C[[g]]-module by this identity; division by r is valid at fixed nonzero physical coupling, or after formal localization, not in the ordinary g-adic complex. No all-order comparison, page number, or beyond-one-loop effect is implied.

## 4. Exact anomaly reader using matched low fields

In an unbroken supersymmetric vacuum, take a separated mixed J–φ correlator. The vacuum of the original e=0 sector is annihilated by both charges and their adjoints (Cone Theorem 3(29)); the field-order Ward identity for the odd J and even φ is

    0=ω(q_+(J_{− dotβ −}(x) φ(y)))
      =ω((q_+J_{− dotβ −})(x) φ(y))−ω(J_{− dotβ −}(x) Λ_+(y)).

Consequently the exact signed identity is

    ω(J_{− dotβ −}(x) Λ_+(y))
       =(2 r a_phys/3)∂_{x,− dotβ} ω(barφ(x)φ(y)).            (D)

The sign is positive on the right because the graded Leibniz sign on J is negative. Derivation of this identity is independent of κ, stress matching or a generic dimension-four fit. Cross-chiral correlation varies with separation: the charged bilinear running witness and free UV comparison give a nonzero/nonconstant cross-chiral separated scalar correlator, so some corresponding derivative test is nonzero. In a rotation-covariant vacuum a nonzero radial derivative yields a nonzero spinor component on a suitable separation; equivalently use a finite family of independent derivative smears. At such a test, the ratio with factor 3/(2a_phys) reads r, including its fixed complex phase convention. The derivative on the first profile is taken with the usual integration-by-parts sign. J,Λ,φ,barφ are all inherited dimension ≤7/2 fields in #949's common normalization and #953's nested translation normalization. Hence (D) is a concrete separated low-field measurement target in the old physical sector or its matched singleton low-field copies, without requiring the missing general spin-two/stress comparison. No numerical coefficient has been evaluated here. Standard perturbative gamma-trace anomalies have one-loop terms in physical schemes, but this identity by itself neither picks their finite coupling or operator conversion nor determines r(g) from an anomaly formula.

## 5. Condensate and zero-energy projection boundary

With the same e=0 hypothesis, take instead any separated q_+-closed spectator, in particular barφ or any product of anti-chiral bottom fields. The expectation of (B) then vanishes by the vacuum Ward identity, while (C) gives the same derivative-of-constant statement. The same-chiral separated scalar products are constant in all positions (combined with the ordinary ∂_+ relation), as also follows from full chiral SUSY. In a clustered sector this constant is the corresponding power of the sector condensate <barφ>; in a mixed state its finite moments are averages of these powers, using the earlier condensate argument. This explains why the positive finite charge-four sector cannot by itself read r: the single-Q descendant inserted against same-chiral closed spectators is a derivative of a constant, even if the constant is nonzero.

In the e=0 Hilbert space let P₀ project onto translation-invariant vectors (equivalently H=0 by the forward cone). For fixed test h, P₀Q_i=0 on the common energy domain because every zero-energy vector is annihilated by the charges and adjoints (Cone Thm 3(e)). Consequently P₀barΛ(h)Ω=0, P₀∂barφ(h)Ω=0 and P₀(q_+J_{− dotβ −})(h)Ω=0. The derivative conclusion also follows directly from translation invariance of the projection. The condensate bottom state may have a nonzero P₀ component. Thus the anomaly-induced lifting acts in positive-energy source correlations and can be nontrivial even if every condensate vanishes. It cannot be proved nonzero from the zero-energy projection alone, or vice versa. If the bottom barφ were itself q_+-exact in the actual separated local operator domain, all supersymmetric-sector condensates would vanish by vacuum invariance; finite-regulator positive topology does not rule this out until the continuum source lower bound is established.

This gives an exact conditional physical distinction from the neutral curvature-square task: a different nonzero local SUSY action established by the already-proved anomaly theorem, with an independent free source-and-target cohomology comparison, and a concrete mixed physical reader. It does not determine genuine beyond-perturbative differences, a full local quantum product/chiral ring relation, a higher-loop differential, or a nonperturbative correction to κ.