# Local current variations and the exact Hamiltonian graph

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · F01–F10 and U11 · 29 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
Input `82d5867acb379fdfedac52a82e96818843433378`. Same fitted massless
SU(2) adjoint half-overlap, periodic links, four antiperiodic spin axes
and signed normalization. Conditional Lean results on one physical space.

* [Flux §§1–2, (2),(4)](overlap_sector_flux_dec26.md) `079eced5d5d0d67d1eac5d952c66d3c8f75ae13b`,
  [profiles §5](overlap_norm_charges_dec26.md) `1e98715c10fbfb5ad50f63ccba0405e9e37b9994`.
* [Algebra (13),(17)](overlap_supercharge_algebra_dec25.md) `5d6e73239bb2937d3225e85794f27910c7446791`,
  [domains (1)–(3)](overlap_closed_adjoint_domains_dec26.md) `cbd6364eb3c9711ddb11467f45c0b2a3a212411e`,
  [frames §1](overlap_sector_frames_dec26.md) `5700b47d1f3d8f76f2afa18e2262a5648991b949`.
* [Lower Pauli frame](../mass_gap_u11_actual_word_graph_lower_pauli_20261229/README.md)
  `741ffbf3d932525ed7739c9f0b86a0fdefae792a`, [common sectors §4](overlap_common_fields_dec29.md)
  `7026cba3501b4fbd0faed2a94964ac7089d8ca5d`.
* [Continuum](../mass_gap_formal_20261227/LocalBounds/Continuum.lean)
  `6f6f33ad07eb2aea5de3bc9b29779ecd0d82ccea`, lines 66–81, 243–310,
  2257–2337, 4825–4868 and 4943–4961. [Small](../mass_gap_formal_20261227/LocalBounds/Small.lean)
  `09c3ae6dd3667994183eae1c11eb3d4d0e836273`, lines 702–789.
  [Kai Xu v2](https://arxiv.org/abs/2612.20720v2), source SHA-256
  `8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

## 1. Elementary tests

Use the lower Pauli frame above. In terms of the primary coefficient
$a$ of Algebra and $\varepsilon=\mathrm i\sigma_2$ the comparison is
$$
 P_{\rm f}=(H,-\mathbf P_{\rm primary}),\qquad
 Q_{\rm f}=\sqrt{2/a}\,\varepsilon Q_{\rm primary}^\dagger,\qquad
 \bar Q_{\rm f}=\sqrt{2/a}\,\varepsilon Q_{\rm primary}.
$$
The Lean argument starts in this frame. Its momentum bispinor has rows
$(P_0+P_3,P_1-\mathrm iP_2)$ and $(P_1+\mathrm iP_2,P_0-P_3)$.
The primary comparison is a separate input.

For each integer radius use the two odd polynomial smears of
[LocalCurrent](FieldMatch/SurfaceCurrent.lean). The intended profiles
are the fixed real profiles of Flux §2. With $\Gamma$ the grading and
$T$ one such smear, its action on a polynomial $X$ is
$$
 [T,X\}=TX-\Gamma X\Gamma T .
$$
Assume eventual constancy of this action on each elementary generator.
Require $\langle T\Omega,X\Omega\rangle$ and
$\langle T^\dagger\Omega,X\Omega\rangle$ to tend to zero for each
fixed polynomial, using the actual finite-radius dagger. Flux (2)
motivates this weak input even when the norm grows as $R^{1/2}$.

[CurrentSurfaces](FieldMatch/SurfaceFrame.lean) also requires that on
each elementary generator, eventually at a common radius for the two
factors, the following actions vanish.

* Ordinary commutation with $\{T_i,T_j\}$ and with
  $\{T_i,T_j^\dagger\}$ minus twice the $i,j$ entry of the momentum
  bispinor, for the two component labels $i,j$.
* Graded commutation with $[P_\mu,T_i]$ for each translation component.

The threshold can depend on the generator. No vacuum limit of a product
of two surface charges enters.

## 2. Completion on the same space

[SurfacePlateau](FieldMatch/SurfacePlateau.lean) and
[SurfaceCurrent](FieldMatch/SurfaceCurrent.lean) use
$$
 \begin{aligned}
 [T,XY\}&=[T,X\}Y+\Gamma X\Gamma[T,Y\},\\
 [T^\dagger,X\}&=-[T,\Gamma X^\dagger\Gamma\}^\dagger,\\
 [T,[U,X\}\}+[U,[T,X\}\}&=[TU+UT,X]
 \end{aligned}
$$
for odd $T,U$. Algebra induction gives eventual constancy for every
polynomial. Its value is again a polynomial. For a double variation,
first fix the two inner values and then take a common radius large
enough for the outer actions on those fixed values.
[SurfaceDouble](FieldMatch/SurfaceDouble.lean) gives the mixed
commutators. Inverting the four bispinor entries gives polynomial
membership of every $[P_\mu,X]$.

Apply the stabilized action to $\Omega$. For fixed polynomials $X,Y$
the unwanted term in its matrix element is
$$
 \langle\Gamma X\Gamma T\Omega,Y\Omega\rangle
   =\langle T\Omega,\Gamma X^\dagger\Gamma Y\Omega\rangle
   \longrightarrow 0 .
$$
[SurfaceWard](FieldMatch/SurfaceWard.lean) therefore obtains the
adjoint pairing. The translation and double variations give
[the word identities](FieldMatch/SurfaceBridge.lean). For a word
vector $x$, writing $Q_i x,\bar Q_i x$ for these two readings,
[FluxGram](FieldMatch/FluxGram.lean) gives
$$
 \sum_{\substack{i\in\{0,1\}\\\mathrm{spin\ components}}}
 (\|Q_i x\|^2+\|\bar Q_i x\|^2)=4\operatorname{Re}\langle x,Hx\rangle .
 \tag{1}
$$
In particular the readings vanish on every word relation.
Positivity and Hilbert cyclicity give approximation in the graph of
$H$ by [FluxFields](FieldMatch/FluxFields.lean) and
[SurfacePolynomial](FieldMatch/SurfacePolynomial.lean).
Equation (1) gives Cauchy images. The weak time identity places
the images in the domain of $H$ and iterates on smooth vectors by
[FluxHamiltonian](FieldMatch/FluxHamiltonian.lean) and
[FluxSmooth](FieldMatch/FluxSmooth.lean). Thus
[chargeOfSurface](FieldMatch/SurfaceBridge.lean) constructs the smooth
charges. [SurfaceRepresentation](FieldMatch/SurfaceRepresentation.lean)
recovers their polynomial variations as operator identities.

## 3. Maximal domains

For an operator $A$ reducing the energy cuts $P_n$ on the smooth
domain, write $\overline A$ for its closure. The adjoint pairing and
$P_n\to1$ strongly give
$$
 (\overline A)^*=\overline{A^\dagger},\qquad
 (x,y)\in\operatorname{graph}\overline A
 \ \Longleftrightarrow\quad
 A P_n x=P_n y\quad(n\in\mathbb N).
$$
See [ChargeCutGraph](FieldMatch/ChargeCutGraph.lean) and
[ChargeCutDomain](FieldMatch/ChargeCutDomain.lean).
Write $Q_i$ now for the closed operators. For any two complex
coefficients $z,w$, let $T$ be the closure of $zQ_0+wQ_1$ on the smooth
domain. [ChargeClosedSpin](FieldMatch/ChargeClosedSpin.lean) proves
$T^2x=0$ on $D(T)$ and identifies the closed real charge with
$T+T^*$ on $D(T)\cap D(T^*)$ by splitting the squared norm on each cut.
[PhysicalChargeGraph](FieldMatch/PhysicalChargeGraph.lean) proves
self-adjointness and the exact graph of its square by the directional
momentum formula on all cuts. The two coordinate real charges have
joint kernel $\mathbb C\Omega$ by [ChargeVacuum](FieldMatch/ChargeVacuum.lean).

Equation (1) on $P_n x$ gives the common first domain by boundedness of
$\operatorname{Re}\langle P_n x,H P_n x\rangle$ over $n$. On smooth
vectors [ChargeSecondEnergy](FieldMatch/ChargeSecondEnergy.lean) gives
$$
 \sum_{\substack{i\in\{0,1\}\\\mathrm{spin\ components}}}
 \operatorname{Re}\big(
   \langle Q_i x,HQ_i x\rangle+
   \langle Q_i^*x,HQ_i^*x\rangle\big)=4\|Hx\|^2 .
$$
Applying this to the cuts proves that the common domain of all sixteen
ordered products is $D(H)$ by [ChargeSecondDomain](FieldMatch/ChargeSecondDomain.lean).
Even the four diagonal products suffice. On their common domain,
$$
 \sum_{\substack{i\in\{0,1\}\\\mathrm{spin\ components}}}
       (Q_i Q_i^* x+Q_i^*Q_i x)=4y
 \quad\Longleftrightarrow\quad (x,y)\in\operatorname{graph} H .
$$
Indeed the left side gives $4H P_n x=4P_n y$ at every cut.
[ChargeHamiltonian](FieldMatch/ChargeHamiltonian.lean) proves both
directions including existence of the products for $x\in D(H)$.
[ChargeBrackets](FieldMatch/ChargeBrackets.lean) keeps each mixed or
same-chirality relation on the intersection of its two product domains.

## 4. Conditional gap implication

[SurfaceIdentity](FieldMatch/SurfaceIdentity.lean) tests the elementary
variations against polynomial pairs for the supplied continuum
superalgebra. Agreement and the common vacuum give equality first on
polynomial states and then on the smooth domain. The four translations
follow from the mixed products. [gap_of_current_surfaces](FieldMatch/SurfaceGap.lean)
therefore supplies the charge and its identification in Common sectors
§4, with [closed graph conclusions](FieldMatch/SurfaceClosed.lean) on
the same Hilbert space. The common conull set and sector-dependent
threshold retain their original quantifiers.

The graph construction alone uses no supplied superalgebra. The gap
implication still takes the continuum sector with its superalgebra,
elementary matching, charts, spin, current and stress laws, ambient
entries, angular and magnetic inputs of Common sectors §4. Neither
the physical realization of §1 on the selected lattice limit nor
existence of matching sectors is established here. No score change.
