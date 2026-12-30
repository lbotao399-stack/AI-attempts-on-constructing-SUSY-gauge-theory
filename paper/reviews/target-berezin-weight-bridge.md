# Exact finite Target-to-Step03 bridge at PR #1639

Independent mathematical donor, OpenAI family NP. Exact base head 865909dca798f19008119b8e704901a53fded493. Target.lean defines ExteriorAlgebra/Berezin and Wilson c; Step03 proves positivity for its normalized permutation Pfaffian and abstract Weight. The following identifies them as mathematics, including finite source coefficients, with explicit Lean port plan. No independent compiled patch or T/R upgrade: available checkout read-only.

## 1. Top-wedge identity for actual unnormalized permutation Pfaffian

Let I = Component N, J = Lattice N × Fin 3 × Bool, e = pairs N : J × Bool ≃ I, k=card J, card I=2k, all literal Paper.Symmetry definitions. Write Λ=ExteriorAlgebra over ℂ on Component N → ℂ, λ_p=ι(Pi.single p 1). Let j:Fin k ≃ J be any bijection. Define b:Fin(2k) ≃ I by b(2r)=e(j(r),false), b(2r+1)=e(j(r),true), and o=Fintype.equivFin I, the actual Target top-volume order. Put

    ε_N = det[columns e_{o(b(l))}]_{l=0}^{2k−1} ∈ {−1,+1}.

It is the permutation sign of o∘b, hence nonzero. The target Berezin integral B is the linear map induced by the alternating volume form (Pi.basisFun…).det in degree card I and zero in every other degree. For ANY sequence f:Fin m→I, its value on λ_{f(0)}⋯λ_{f(m−1)} is zero unless m=2k. If m=2k it is the determinant whose l-th column is the coordinate vector indexed by o(f(l)); in particular zero if f repeats an entry. This follows directly from ExteriorAlgebra.liftAlternating_apply_ιMulti, as used by TargetTests.test_berezin_top; no Gaussian identity assumed.

For arbitrary matrix M on I put q(M)=½Σ_{p,q} M_{pq} λ_p λ_q. Target.gaussian(M)=Σ_{r=0}^{2k} q(M)^r/r!. Every monomial in q(M)^r has exterior degree 2r, so only r=k survives the target Berezin map. Distribute the ordered product of k sums, without commuting degree-one factors:

    B(gaussian(M))
      = (2^k k!)^{-1} Σ_{f:Fin(2k)→I}
          [∏_{r=0}^{k−1} M_{f(2r),f(2r+1)}]
          det[e_{o(f(l))}]_l.                                           (1)

This holds for all M, skew or not. Noninjective f terms vanish by repeated determinant columns. Every remaining f is bijective, with unique form f=e ∘ s ∘ b0 where b0(2r)=(j(r),false), b0(2r+1)=(j(r),true), s∈Perm(J×Bool). Indeed s=e⁻¹∘f∘b0⁻¹. The determinant in (1) is ε_N · sign(s) by permutation multiplicativity (sign invariant under conjugation by b0). The scalar product equals ∏_{i∈J} M_{e(s(i,false)),e(s(i,true))}, reindexed by j. There is no commuting of odd Grassmann variables here. Thus for the EXACT definition of Paper.pfaffian(e,M), which is 2^k k! times the conventional Pfaffian,

    B(gaussian(M)) = ε_N /(2^k k!) · Paper.pfaffian(e,M).               (2)

In particular C=onSpin chargeConj, Paper.charge_ne proves raw Pf(e,C)≠0 (charge_pairing and pfaffian_pairing). Define c_N=B(gaussian(C)) = ε_N Pf(e,C)/(2^k k!) ≠0. With M=C massive(cut,U,m)+J_source, substitute into (2):

    B(gaussian(C D_m+J_source)) = c_N · gluinoIntegral(cut,U,m,J_source).

No inverse, no assumption D_m invertible; valid through every exact zero mode. Target orientation is not tacitly identified with pairs orientation; c_N is one fixed nonzero constant independent of field, mass, cutoff density and source.

## 2. Exact finite insertions, not just empty scalar

For ordered even word F=λ_{p_1}⋯λ_{p_{2r}}, repeated generator words are zero. For each pair define skew source J_j with entry (p_{2j−1},p_{2j}) +1 and reverse −1, others zero. Then q(J_j)=λ_{p_{2j−1}}λ_{p_{2j}} exactly: the factor ½ cancels the two anticommuting contributions. Homogeneous even-degree exterior elements commute. Thus q(M), q(J_j) commute and q(J_j)^2=0. The finite exponential obeys the commuting binomial/multinomial law because all higher exterior degrees vanish, hence

    gaussian(M+Σ_j t_j J_j)
      = gaussian(M) ∏_j (1+t_j q(J_j)).

Taking the coefficient t_1⋯t_r in the actual source polynomial yields B(gaussian(M)F) and c_N times the same coefficient of gluinoIntegral by (2). Any odd word has zero Berezin expectation since bare exponential even and top degree 2k even. So the bridge covers exterior polynomials by finite linearity, including actual local field strengths/bilinears and finite product insertions, at all zero modes. If insertion coefficient depends continuously on gauge field, apply pointwise before Haar integration. Integrability follows from Step03 for every fixed source value and continuous scalar coefficient: every coefficient of a finite multivariate polynomial over ℂ is a fixed finite linear combination of evaluations by Vandermonde interpolation. Thus no gauge-dependent Pfaffian division.

## 3. Actual Target Wilson cutoff gives Step03 Weight

Fix N positive, c:SU2→ℝ with IsCutoff c, β∈ℝ. Actual Target Wilson density w(U)=∏_{x,i<j} exp(β Re Tr U_p/2)c(U_p) on all fine GaugeField(N*2) is continuous, nonnegative, gauge invariant and positive at trivial field by finite products, exact gauge plaquette conjugation, trace cyclicity, c.classFunction, c.one, exp positive. Prove w.density U≠0 implies Regular(fermionLinks U). Let ε=1/1000, actual IsCutoff cap in same matrix operator norm. Nonzero product implies every chosen fine plaquette c(U_p)≠0. Opposite orientation at same vertex is inverse; for unitary g, ||g⁻¹−I||=||g−I||; hence all directed fine plaquettes have chord≤ε.

For coarse base x, z=fineSite x, let H(w) be unitary fine link product along word w containing two positive i and two positive j steps. Actual fermionLinks coarse plaquette is H(iijj)H(jjii)⁻¹ by literal fineSite plus two-unit-step identity. Compare ordered words

    iijj → ijij → jiij → jiji → jjii.

Each arrow is one adjacent i,j transposition, at actual fine intermediate base z plus prefix. Subpaths U_i(y)U_j(y+i), U_j(y)U_i(y+j) share endpoints and their unitary quotient is the fine plaquette at y. Their norm difference is exactly that plaquette chord. Common unitary prefix/suffix preserves the norm. Triangle gives ||H(iijj)−H(jjii)||≤4ε, so coarse fundamental chord≤4ε. No global gauge triviality needed; periodic wrap/repeated path edges allowed.

Adjoint comparison exact. Equip traceless 2×2 complex matrices with Hilbert-Schmidt norm divided by √2; Pauli matrices orthonormal for it. Map v↦Σ_a v_a σ_a is isometric, adjoint_spec identifies Ad(g) with X↦gXg*. For any X,

    gXg*−X = (g−1)Xg* + X(g*−1),
    ||gXg*−X||_HS ≤ 2 ||g−1||_op ||X||_HS,

using left/right operator-norm bounds on Hilbert-Schmidt norm and unitary invariance, proved by summing column/row squared vector norms. Thus ||Ad(g)−I||_op≤2||g−1||_op. Coarse adjoint chord≤8ε=.008<1/60, exactly Regular, with no extra volume/topology assumption. This establishes actual Weight for Target.wilsonWeight, not merely the example cutoffWeight.

Index separation. Step04 third conjunct needs stronger original fundamental cap ε_B depending on B≥B0 and lattice sizes N=2MB. The .008 adjoint bound does not establish this or imply index4 itself. To bind Step04 choose fixed B (appropriate permitted power/divisible original block) and microscopic c supported within min(1/1000,ε_B), retain actual N=2MB or extend index theorem to actual sizes. Such a smooth positive-type class collar can be made by choosing nonzero smooth central nonnegative bump f supported sufficiently close to identity, c=f*check f with check f(g)=f(g⁻¹). Then c(1)>0, c≥0, central, smooth, positive type by convolution square, support in product of the small neighborhoods. Indeed for arbitrary points g_i and coefficients z_i the positive-type matrix is Gram of translated copies of f in Haar L2 (orientation conjugation immaterial for real f symmetric under inverse). This witnesses the stronger collar existentially, not every IsCutoff c; Step04 cutoffWeight alone, a coarse adjoint test, cannot replace fundamental cap. No assumption B depending on N.

## 4. Actual normalization and implementation plan

Set cut=(fun _=>N/2) exactly as Target.latticeIntegral. massive(cut,U,0)=overlap(cut,U). Section 1 and actual Weight constructor give

    latticeIntegral β c (fun _=>1)
      = c_N · functional w cut 0 0 (fun _=>1),

by linearity of Haar integration. Step03 proves second factor positive, c_N≠0, so exact Target denominator nonzero. Original positive normalized gauge measure divides same positive density w(U)·gluinoIntegral(cut,U,0,0) by its integral; orientation constant cancels. Section 2 transfers every actual finite polynomial in Target fields. Not a changed lattice law or new normalization. Mathematical bridge supplied; Lean target still needs explicit theorem and Step04's independent contact/index obligations remain.

Suggested new Paper.TargetBridge (import Target and Step04, or separate Gaussian/Weight files; no change target definitions/scorer):

1. k via card(Lattice N × Fin 3 × Bool). Prove card Component=2*k using pairs equivalence and Fintype.card_prod. Construct pairOrder b via Fin k≃J and consecutive two positions (Fin div2/mod2 or standard finProdFinEquiv with Bool≃Fin 2); prove b 2r and b(2r+1) rewrites.
2. Generalize TargetTests.test_berezin_top to berezin_word for any f:Fin m→Component via liftAlternating_apply_ιMulti and ιMulti_apply; if card≠m zero, otherwise determinant in actual Fintype basis. Extract sign of b determinant, nonzero by permutation determinant. No need compute canonical orientation numerically.
3. Ordered expansion q(M)^r as sum over sequences f:Fin(2*r)→Component of products of scalar M entries times List.ofFn(λ∘f).prod. Induct on r with noncommutative multiplication distributivity, Fin(2r+2) equivalence with Fin(2r)⊕Fin2, append list product; no individual exterior generator commutation. Move only scalar multiples. Apply berezin_word and sum linearity. Terms r≠k vanish. At r=k restrict sum to bijective f (repeated columns determinant zero), reindex by Perm(J×Bool), use permutation signs. Matches existing Pfaffian.pfaffian_congr technique restricting full functions to permutations.
4. Name berezin_gaussian_eq_const_pf and berezin_gaussian_charge_ne. Rewrite mass=0, divide by actual charge_ne. Arbitrary pair insertion coefficient identities by exact commuting degree-even exterior exponential (distinct finite polynomial lemma; use test_gluino_anticommute for explicit source pairs). Avoid analytic inverse.
5. Weight subfile prove actual fine-links rectangle path swap via fineSite, unitStep, modular arithmetic and unitary norm equalities. Adjunction norm compare through Pauli orthonormal Frobenius norm/conjugation; direct columns and induced operator norm characterization. Build wilsonWeightAsWeight with each Weight field. Integrate constant c_N and Step03 yields latticeIntegral_one_ne_zero. Transfer source polynomial coefficient integrability as above. Scalar bridge already fixes exact target denominator; complete source bridge follow-on.
6. Do not infer Step04 index support from Regular. Add separate chosen fundamental collar/size lemma and differentiated axial/gauge polynomial contacts (exact Dp formula).

All statements finite mathematical proofs here, not machine-replayed. Exact original target and Pf definitions from immutable head. No claim automatic R3 objection removal, second-kernel verification or continuum proof.

## Independent mathematical review

D01 (OpenAI model family, separate source reviewer) checked the exact mathematical normalization, target orientation, finite-word/source expansions, zero-mode handling, physical fine-to-coarse plaquette bound, and separate index collar. ACCEPT at this mathematical scope. No exact Lean 4.32 replay has been performed.
