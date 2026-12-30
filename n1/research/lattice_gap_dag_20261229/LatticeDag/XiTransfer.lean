import LatticeGap.Xi.Root

/-!
# `AuxiliaryTransfer` from four statements

[MG Nonvanishing §§1-3; `review/gemini2/REPORT.md` §2.3]. `ω` is the vacuum functional, `ν` the functional
on a torus of side `d`. The four leaves are statements about these functionals, without a lattice:

* `ConstantPair`: a pair whose derivatives vanish is constant. Analysis only.
* `LocalWard`: the Ward identity of `Q̄_-` near one field passes from `ω` to `ν` by the common expansion.
* `TorusSum`: a local Ward identity on the torus gives that total variations vanish.
* `ShellLimit`: the coefficient of `φφ` at dimension six is asymptotically invariant and closed.

Proved here: the derivatives of `φ` are `Q̄_-` variations, `ω(φφ)` and `ν(φφ)` are constants `ξ`, `ξ_P`, and
`ξ_P = ξ`. No average over the rotation group is needed.
-/

noncomputable section

open scoped Topology SchwartzMap InnerProductSpace GoT.LineDeriv
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi

namespace LatticeDag.Xi

/-! ## Leaves -/

/-- Compact supports in `Q` whose differences avoid `Z`. -/
def Ok (Q Z : Set E4) (f g : Test) : Prop :=
  (HasCompactSupport f ∧ tsupport f ⊆ Q) ∧ (HasCompactSupport g ∧ tsupport g ⊆ Q) ∧
    ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, x - y ∉ Z

/-- **Leaf.** A bilinear functional of two tests that is bounded on compact supports and vanishes on
derivatives is a constant times the two integrals. Reason: it is a distribution that is locally constant on
`{(x, y) ∈ Q × Q | x - y ∉ Z}`, and this set is connected, since `Z` is countable and the dimension is four.
Source: standard; used without proof in [MG Nonvanishing §2 (6)] and [OA Chiral ring relation §6].
Owner: upstream, see `WANTED.md`. Closest theorem: none in Lean; `GoT.ValueSquared` treats ordered times only. -/
def ConstantPair : Prop :=
  ∀ Q Z : Set E4, IsOpen Q → Convex ℝ Q → Q.Nonempty → IsClosed Z → Z.Countable →
    ∀ B : Test → Test → ℂ,
      (∀ (c : ℂ) (f f' g : Test), Ok Q Z f g → Ok Q Z f' g → B (c • f + f') g = c * B f g + B f' g) →
      (∀ (c : ℂ) (f g g' : Test), Ok Q Z f g → Ok Q Z f g' → B f (c • g + g') = c * B f g + B f g') →
      (∀ K L : Set E4, IsCompact K → IsCompact L → K ⊆ Q → L ⊆ Q → (∀ x ∈ K, ∀ y ∈ L, x - y ∉ Z) →
        ∃ (C : ℝ) (S : Finset (ℕ × ℕ)), ∀ f g : Test, tsupport f ⊆ K → tsupport g ⊆ L →
          ‖B f g‖ ≤ C * (S.sup (schwartzSeminormFamily ℂ E4 ℂ) f * S.sup (schwartzSeminormFamily ℂ E4 ℂ) g)) →
      (∀ μ f g, Ok Q Z f g → B (partialT μ f) g = 0 ∧ B f (partialT μ g) = 0) →
      ∃ c : ℂ, ∀ f g, Ok Q Z f g → B f g = c * (∫ x, f x) * ∫ x, g x

/-- The hypotheses of `AuxiliaryTransfer`. -/
structure Pair (T : Theory) (ω ν : Word T.L → ℂ) (ch : Module.End ℂ T.L) (d : ℝ) (r : ℕ → ℝ) : Prop where
  clauses : LabelClauses T
  d_pos : 0 < d
  r_pos : ∀ j, 0 < r j
  r_lim : Tendsto r atTop (𝓝 0)
  vac : EuclideanVacuum T ω ch
  rules : Rules T (SepP d) ν
  periodic : Periodic T d ν
  common : CommonExpansion T d ω ν r

/-- The flux of `J` around one field on the torus is the variation of this field. The cutoff `F` is one near
the field, and its support meets neither the other fields nor the translates of the field by periods. -/
def WardP (T : Theory) (d : ℝ) (ν : Word T.L → ℂ) (J : Fin 4 → T.L) (δ : Module.End ℂ T.L) : Prop :=
  ∀ (V : T.L) (g F : Test) (l : Word T.L), SepP d (tests ((V, g) :: l)) →
    HasCompactSupport F → tsupport F ⊆ cube d →
    (∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, F x = 1) →
    (∀ x ∈ tsupport F, ∀ y ∈ tsupport g, ∀ k : Fin 4 → ℤ, (∀ μ, x μ = y μ + d * k μ) → k = 0) →
    (∀ f ∈ tests l, ∀ x ∈ tsupport F, ∀ y ∈ tsupport f, Apart d x y) →
    ∑ μ, ν ((J μ, partialT μ F) :: (V, g) :: l) = ν ((δ V, g) :: l)

/-- **Leaf.** The Ward identity of `Q̄_-` near one field holds in `ν`. Take the common expansion for the
current and the field, sum over a small sphere: the exponent is `3 + (m + 1 + 2 - 7 - m)/2 - 1/10 = 9/10`, and
the coefficients are identified in `ω`.
Source: [MG Nonvanishing §1 (2)-(4)]. Owner: nobody.
Closest theorem: `SeparatedVariation.periodic` (OA CommonRing, `871fd006d`) starts from the finite expansion
rows as assumptions and does not derive them from `CommonExpansion`. -/
def LocalWard : Prop := ∀ T ω ν ch d r, Pair T ω ν ch d r → WardP T d ν (fun μ => T.Jb μ 0) (T.δb 0)

/-- **Leaf.** On a torus a conserved odd current with a local Ward identity has zero total variation. The
variation `δ` must be odd too: otherwise a varied field cannot pass an odd field. Proof: a
partition of unity on the torus, conservation away from the fields, and `Periodic`. No expansion is used.
Source: [MG Nonvanishing §1 (5)]. Owner: upstream, see `WANTED.md`.
Closest theorem: `PeriodicRows.descend` (OA CommonRing) passes to the quotient by periods, with finite rows as
input. -/
def TorusSum : Prop :=
  ∀ (T : Theory) (d : ℝ) (ν : Word T.L → ℂ) (J : Fin 4 → T.L) (δ : Module.End ℂ T.L), 0 < d →
    Rules T (SepP d) ν → Periodic T d ν → (∀ μ, T.par (J μ) = -J μ) →
    (∀ V, T.par (δ V) = -δ (T.par V)) → ∑ μ, T.der μ (J μ) = 0 → WardP T d ν J δ → ∀ l, SepP d (tests l) → varied δ ν [] l = 0

/-- `χ x` depends only on `‖x‖`. -/
def Radial (χ : Test) : Prop := ∀ x y, ‖x‖ = ‖y‖ → χ x = χ y

/-- The branch of `CommonExpansion` for `ω` and the pair `φφ` at dimension six. -/
def PhiExpansion (T : Theory) (ω : Word T.L → ℂ) (r : ℕ → ℝ) (χ₁ χ₂ ψ : Test) (D : ℕ → T.L) : Prop :=
  ∀ h₁ h₂ e : ℕ → E4 → Test, (∀ j z, Scaled (r j) z χ₁ (h₁ j z)) → (∀ j z, Scaled (r j) z χ₂ (h₂ j z)) →
    (∀ j z, Scaled (r j) z ψ (e j z)) → ∀ (l : Word T.L) (K : Set E4), IsCompact K → SepA (tests l) →
      (∀ f ∈ tests l, Disjoint K (tsupport f)) → ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
        ‖ω ((T.φ, h₁ j z) :: (T.φ, h₂ j z) :: l) - ω [(T.φ, h₁ j z), (T.φ, h₂ j z)] * ω l -
          ω ((D j, e j z) :: l)‖ ≤ C * r j ^ (9 / 10 : ℝ)

/-- A sequence of labels tends to zero. -/
def Small {L : Type} [AddCommGroup L] [Module ℂ L] (V : ℕ → L) : Prop :=
  ∀ ℓ : L →ₗ[ℂ] ℂ, Tendsto (fun j => ℓ (V j)) atTop (𝓝 0)

/-- **Leaf.** With radial profiles the coefficient of `φφ` is asymptotically invariant under rotations and
under the charge modulo four, and asymptotically closed under `Q̄_-`. The symmetry holds for the left side of
the expansion, and finitely many words separate the labels of `dim 12` and `dim 13`.
Source: [MG Nonvanishing §3 (8), (9)]. Owner: nobody.
Closest theorem: `actual_rotated_scalar_equal` (`958d1cada`) assumes the averaged coefficient is closed. -/
def ShellLimit : Prop :=
  ∀ T ω ch, LabelClauses T → EuclideanVacuum T ω ch → ∀ r : ℕ → ℝ, (∀ j, 0 < r j) → Tendsto r atTop (𝓝 0) →
    ∀ χ₁ χ₂ ψ : Test, SepA [χ₁, χ₂] → HasCompactSupport ψ → Radial χ₁ → Radial χ₂ → Radial ψ →
      ∫ x, ψ x = 1 → ∀ D : ℕ → T.L, (∀ j, D j ∈ T.dim 12) → PhiExpansion T ω r χ₁ χ₂ ψ D →
        (∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → Small fun j => T.rot (A, B) (D j) - D j) ∧
        (Small fun j => ch (D j) - D j) ∧ Small fun j => T.δb 0 (D j)

/-! ## The derivatives of `φ` are variations -/

section Derivative

open scoped Classical

variable {T : Theory} {ω : Word T.L → ℂ} {ch : Module.End ℂ T.L}

theorem Rules.add {dom : List Test → Prop} {ν : Word T.L → ℂ} (h : Rules T dom ν)
    (l₁ l₂ : Word T.L) (V W : T.L) (f : Test) (hd : dom (tests (l₁ ++ (V, f) :: l₂))) :
    ν (l₁ ++ (V + W, f) :: l₂) = ν (l₁ ++ (V, f) :: l₂) + ν (l₁ ++ (W, f) :: l₂) := by
  simpa using h.label l₁ l₂ V W 1 f hd

theorem partial_apply (μ : Fin 4) (f : Test) (x : E4) :
    partialT μ f x = fderiv ℝ f x (EuclideanSpace.single μ 1) := rfl

theorem partial_support (μ : Fin 4) (f : Test) : tsupport (partialT μ f) ⊆ tsupport f :=
  closure_minimal (fun x hx => by
    by_contra n
    refine hx ?_
    rw [partial_apply, (not_mem_tsupport_iff_eventuallyEq.1 n).fderiv_eq]
    simp) (isClosed_tsupport _)

theorem partial_compact {μ : Fin 4} {f : Test} (h : HasCompactSupport f) : HasCompactSupport (partialT μ f) :=
  h.of_isClosed_subset (isClosed_tsupport _) (partial_support μ f)

/-- The derivative of a cutoff vanishes where the cutoff is one. -/
theorem partial_away {μ : Fin 4} {F : Test} {O : Set E4} (hO : IsOpen O) (h1 : ∀ x ∈ O, F x = 1) :
    Disjoint (tsupport (partialT μ F)) O := by
  rw [Set.disjoint_left]
  intro x hx hO'
  refine (not_mem_tsupport_iff_eventuallyEq.2 ?_) hx
  filter_upwards [hO.mem_nhds hO'] with y hy
  rw [partial_apply]
  have : (F : E4 → ℂ) =ᶠ[𝓝 y] fun _ => 1 := by filter_upwards [hO.mem_nhds hy] with z hz using h1 z hz
  rw [this.fderiv_eq]; simp

theorem sepA_cons {f : Test} {l : List Test} :
    SepA (f :: l) ↔ (HasCompactSupport f ∧ ∀ g ∈ l, Disjoint (tsupport f) (tsupport g)) ∧ SepA l := by
  simp only [SepA, List.mem_cons, forall_eq_or_imp, List.pairwise_cons]; tauto

theorem sepA_shrink {f f' : Test} {l : List Test} (h : SepA (f :: l)) (c : tsupport f' ⊆ tsupport f) :
    SepA (f' :: l) := by
  rw [sepA_cons] at h ⊢
  exact ⟨⟨h.1.1.of_isClosed_subset (isClosed_tsupport _) c, fun g hg => (h.1.2 g hg).mono_left c⟩, h.2⟩

theorem ext_label (v : EuclideanVacuum T ω ch) {V W : T.L}
    (h : ∀ g l, SepA (tests ((V, g) :: l)) → ω ((V, g) :: l) = ω ((W, g) :: l)) : V = W := by
  by_contra n
  obtain ⟨g, l, hs, hn⟩ := v.separating (V - W) (sub_ne_zero.2 n)
  have hs' : SepA (tests ([] ++ (W, g) :: l)) := by simpa [tests] using hs
  have e := v.rules.label [] l W V (-1) g hs'
  simp only [List.nil_append, neg_smul, one_smul] at e
  rw [neg_add_eq_sub] at e
  exact hn (by rw [e, h g l (by simpa [tests] using hs)]; ring)

theorem δb_der (v : EuclideanVacuum T ω ch) (μ : Fin 4) (V : T.L) : T.δb 0 (T.der μ V) = T.der μ (T.δb 0 V) := by
  refine ext_label v fun g l hs => ?_
  have hs' : SepA (g :: tests l) := by simpa [tests] using hs
  have hs0 := sepA_cons.1 hs'
  have cl : IsClosed (⋃ f ∈ (tests l).toFinset, tsupport (f : Test)) :=
    isClosed_biUnion_finset fun f _ => isClosed_tsupport _
  obtain ⟨F, cF, sF, F1, -⟩ := Band.exists_cutoff (K := tsupport g) hs0.1.1 cl.isOpen_compl (by
    intro x hx hx'
    simp only [Set.mem_iUnion, List.mem_toFinset] at hx'
    obtain ⟨f, hf, hxf⟩ := hx'
    exact Set.disjoint_left.1 (hs0.1.2 f hf) hx hxf)
  obtain ⟨O, hO, gO, O1⟩ := mem_nhdsSet_iff_exists.1 F1
  have far : ∀ f ∈ tests l, Disjoint (tsupport F) (tsupport f) := fun f hf => by
    rw [Set.disjoint_left]
    intro x hx hxf
    exact sF hx (Set.mem_biUnion (List.mem_toFinset.2 hf) hxf)
  have w1 := (v.fluxb 0).ward (T.der μ V) g F l hs cF ⟨O, hO, gO, O1⟩ far
  have hs2 : SepA (partialT μ g :: tests l) := sepA_shrink hs' (partial_support μ g)
  have w2 := (v.fluxb 0).ward V (partialT μ g) F l (by simpa [tests] using hs2) cF
    ⟨O, hO, (partial_support μ g).trans gO, O1⟩ far
  have sd : ∀ κ, SepA (partialT κ F :: g :: tests l) := fun κ => by
    refine sepA_cons.2 ⟨⟨partial_compact cF, fun f hf => ?_⟩, hs'⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (partial_away hO O1).mono_right gO
    · exact (far f hf).mono_left (partial_support κ F)
  have d1 := v.rules.der [] l (T.δb 0 V) μ g (by simpa [tests] using hs')
  simp only [List.nil_append] at d1
  rw [← w1, d1, ← w2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun κ _ => ?_
  exact v.rules.der [(T.Jb κ 0, partialT κ F)] l V μ g (by simpa [tests] using sd κ)

/-- `x ↦ f (-x)`. -/
def neg (f : Test) : Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ : E4 ≃L[ℝ] E4) f

theorem neg_apply (f : Test) (x : E4) : neg f x = f (-x) := rfl
theorem neg_neg' (f : Test) : neg (neg f) = f := by ext x; simp [neg_apply]

theorem neg_support (f : Test) (x : E4) : x ∈ tsupport (neg f) ↔ -x ∈ tsupport f := by
  have : tsupport (neg f) = (Homeomorph.neg E4) ⁻¹' tsupport f :=
    ((Homeomorph.neg E4).preimage_closure (Function.support f)).symm
  rw [this]; rfl

theorem neg_compact {f : Test} (h : HasCompactSupport f) : HasCompactSupport (neg f) :=
  h.comp_homeomorph (Homeomorph.neg E4)

theorem neg_partial (μ : Fin 4) (f : Test) : partialT μ (neg f) = -neg (partialT μ f) := by
  ext x
  change fderiv ℝ (fun y => f (-y)) x _ = -(fderiv ℝ f (-x) _)
  rw [show (fun y => f (-y)) = f ∘ (ContinuousLinearEquiv.neg ℝ : E4 ≃L[ℝ] E4) from rfl,
    ContinuousLinearEquiv.comp_right_fderiv]
  simp

theorem neg_sepA {l : List Test} (h : SepA l) : SepA (l.map neg) := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf; exact neg_compact (h.1 g hg)
  · rw [List.pairwise_map]
    refine h.2.imp fun {f g} hfg => ?_
    rw [Set.disjoint_left]
    intro x hx hy
    exact Set.disjoint_left.1 hfg ((neg_support f x).1 hx) ((neg_support g x).1 hy)

theorem neg_one_unitary : (-1 : SL2).1 ∈ unitary M2 := by
  rw [show (-1 : SL2).1 = (-1 : M2) from by simp]; simp [unitary.mem_iff]

theorem euc_neg (x : E4) : euc (-x) = (-1 : SL2).1 * euc x * (1 : SL2).1ᵀ := by simp [euc]

theorem euc_inj {x y : E4} (h : euc x = euc y) : x = y := by
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 1) 1
  have c := congrFun (congrFun h 0) 1
  have e := congrFun (congrFun h 1) 0
  simp [euc, tm, pauli, Fin.sum_univ_four, Matrix.sum_apply, Complex.ext_iff] at a b c e
  ext μ
  fin_cases μ <;> simp <;> linarith

/-- The reflection `x ↦ -x` in the word functional. -/
theorem reflect (v : EuclideanVacuum T ω ch) (l : Word T.L) (h : SepA (tests l)) :
    ω (l.map fun p => (T.rot (-1, 1) p.1, neg p.2)) = ω l := by
  refine v.rotate (-1) 1 neg_one_unitary (one_mem (unitary M2)) l _ ?_ h
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  refine fun p _ => ⟨rfl, fun x x' e => ?_⟩
  rw [← euc_neg] at e
  rw [euc_inj e]
  simp [neg_apply]

theorem rot_neg_neg (V : T.L) : T.rot (-1, 1) (T.rot (-1, 1) V) = V := by
  rw [← Module.End.mul_apply, ← map_mul]
  have : ((-1, 1) : SL2 × SL2) * (-1, 1) = 1 := by ext <;> simp
  rw [this]; simp

theorem reflect_der (v : EuclideanVacuum T ω ch) (hφ : ∀ g, T.rot g T.φ = T.φ) (μ : Fin 4) :
    T.rot (-1, 1) (T.der μ T.φ) = (-1 : ℂ) • T.der μ T.φ := by
  refine ext_label v fun g l hs => ?_
  have hs' : SepA (g :: tests l) := by simpa [tests] using hs
  set l' : Word T.L := l.map fun p => (T.rot (-1, 1) p.1, neg p.2) with hl'
  have t' : tests l' = (tests l).map neg := by simp [hl', tests, List.map_map, Function.comp_def]
  have hn : SepA (neg g :: tests l') := by rw [t']; exact neg_sepA hs'
  have back : (l'.map fun p => (T.rot (-1, 1) p.1, neg p.2)) = l := by
    rw [hl', List.map_map]
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun p _ => ?_
    simp [Function.comp, rot_neg_neg, neg_neg']
  have r1 := reflect v ((T.der μ T.φ, neg g) :: l') (by simpa [tests] using hn)
  simp only [List.map_cons, neg_neg', back] at r1
  have d1 := v.rules.der [] l' T.φ μ (neg g) (by simpa [tests] using hn)
  simp only [List.nil_append] at d1
  have hd : SepA (neg (partialT μ g) :: tests l') := by
    rw [t']; exact neg_sepA (l := partialT μ g :: tests l) (sepA_shrink hs' (partial_support μ g))
  have t1 := v.rules.test [] l' T.φ (-1) (neg (partialT μ g)) 0 (by simpa [tests] using hd)
    (by
      have : SepA ((0 : Test) :: tests l') := sepA_shrink hd (by simp [tsupport])
      simpa [tests] using this)
  have t0 := v.rules.test [] l' T.φ (-1) (0 : Test) 0 (by
      have : SepA ((0 : Test) :: tests l') := sepA_shrink hd (by simp [tsupport])
      simpa [tests] using this)
    (by
      have : SepA ((0 : Test) :: tests l') := sepA_shrink hd (by simp [tsupport])
      simpa [tests] using this)
  simp only [List.nil_append, add_zero, smul_zero, neg_smul, one_smul] at t1 t0
  have r2 := reflect v ((T.φ, neg (partialT μ g)) :: l') (by simpa [tests] using hd)
  simp only [List.map_cons, neg_neg', back, hφ] at r2
  have d2 := v.rules.der [] l T.φ μ g (by simpa [tests] using hs')
  have s2 := v.rules.smul [] l (T.der μ T.φ) (-1) g (by simpa [tests] using hs')
  simp only [List.nil_append] at d2 s2
  rw [s2, r1, d1, neg_partial, t1, d2, r2]
  linear_combination (-1 : ℂ) * t0

/-- The variation is odd: turn by `2π` and use the Ward identity. -/
theorem δb_odd (v : EuclideanVacuum T ω ch) (V : T.L) : T.par (T.δb 0 V) = -T.δb 0 (T.par V) := by
  have pp : ∀ U : T.L, T.par (T.par U) = U := fun U => by
    unfold Theory.par
    rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, neg_one_mul, neg_neg]
    change T.rot 1 U = U
    rw [map_one]; rfl
  have turn : ∀ l : Word T.L, SepA (tests l) → ω (l.map fun p => (T.par p.1, p.2)) = ω l := fun l hs => by
    refine v.rotate (-1) (-1) neg_one_unitary neg_one_unitary l _ ?_ hs
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun p _ => ⟨rfl, fun x x' h => ?_⟩
    have : x' = x := euc_inj (by rw [h]; simp)
    rw [this]
  refine ext_label v fun g l hs => ?_
  have hs' : SepA (g :: tests l) := by simpa [tests] using hs
  have hs0 := sepA_cons.1 hs'
  have cl : IsClosed (⋃ f ∈ (tests l).toFinset, tsupport (f : Test)) :=
    isClosed_biUnion_finset fun f _ => isClosed_tsupport _
  obtain ⟨F, cF, sF, F1, -⟩ := Band.exists_cutoff (K := tsupport g) hs0.1.1 cl.isOpen_compl (by
    intro x hx hx'
    simp only [Set.mem_iUnion, List.mem_toFinset] at hx'
    obtain ⟨f, hf, hxf⟩ := hx'
    exact Set.disjoint_left.1 (hs0.1.2 f hf) hx hxf)
  obtain ⟨O, hO, gO, O1⟩ := mem_nhdsSet_iff_exists.1 F1
  have far : ∀ f ∈ tests l, Disjoint (tsupport F) (tsupport f) := fun f hf => by
    rw [Set.disjoint_left]
    intro x hx hxf
    exact sF hx (Set.mem_biUnion (List.mem_toFinset.2 hf) hxf)
  have sd : ∀ κ, SepA (partialT κ F :: g :: tests l) := fun κ => by
    refine sepA_cons.2 ⟨⟨partial_compact cF, fun f hf => ?_⟩, hs'⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (partial_away hO O1).mono_right gO
    · exact (far f hf).mono_left (partial_support κ F)
  let l' : Word T.L := l.map fun p => (T.par p.1, p.2)
  have tl : tests l' = tests l := by simp [l', tests]
  have ll : (l'.map fun p => (T.par p.1, p.2)) = l := by
    simp [l', Function.comp_def, pp]
  have w1 := (v.fluxb 0).ward V g F l' (by change SepA (g :: tests l'); rw [tl]; exact hs') cF ⟨O, hO, gO, O1⟩ (by rw [tl]; exact far)
  have w2 := (v.fluxb 0).ward (T.par V) g F l hs cF ⟨O, hO, gO, O1⟩ far
  have t1 := turn ((T.δb 0 V, g) :: l') (by change SepA (g :: tests l'); rw [tl]; exact hs')
  have t2 := fun μ => turn ((T.Jb μ 0, partialT μ F) :: (V, g) :: l') (by change SepA (partialT μ F :: g :: tests l'); rw [tl]; exact sd μ)
  simp only [List.map_cons, ll] at t1 t2
  have neg1 : ∀ (l₂ : Word T.L) (U : T.L) (f : Test), SepA (f :: tests l₂) → ω ((-U, f) :: l₂) = -ω ((U, f) :: l₂) :=
    fun l₂ U f h => by
      have := Rules.smul v.rules [] l₂ U (-1) f (by simpa [tests] using h)
      simpa using this
  rw [t1, neg1 l _ g hs', ← w1, ← w2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← t2 κ, (v.fluxb 0).odd κ, neg1 _ _ _ (by simpa [tests] using sd κ)]

/-- The derivatives of `φ` are variations. -/
theorem der_exact (hl : LabelClauses T) (v : EuclideanVacuum T ω ch) (μ : Fin 4) :
    ∃ W, T.der μ T.φ = T.δb 0 W := by
  have hc : T.δb 0 (T.der μ T.φ) = 0 := by rw [δb_der v, (hl.multiplet.chiral 0).1, map_zero]
  obtain ⟨W, -, hW⟩ := hl.rotation_trivial 7 _ (hl.spaces.der_dim μ 6 _ hl.multiplet.φ_dim.1) hc (-1)
  rw [reflect_der v (fun g => (hl.multiplet.φ_scalar g).1)] at hW
  refine ⟨(-1 / 2 : ℂ) • W, ?_⟩
  rw [map_smul, ← hW]
  module

end Derivative

/-! ## A vector fixed by `SU(2) × SU(2)` is fixed by `SL(2, ℂ) × SL(2, ℂ)` -/

/-- `diag(z, z⁻¹)`. -/
def dg (z : ℂ) (hz : z ≠ 0) : SL2 := ⟨!![z, 0; 0, z⁻¹], by simp [Matrix.det_fin_two, hz]⟩

/-- A complex rotation of the plane. -/
def tw (a b : ℂ) (h : a ^ 2 + b ^ 2 = 1) : SL2 :=
  ⟨!![a, b; -b, a], by rw [Matrix.det_fin_two]; simp; linear_combination h⟩

/-- Generic matrices are products `dg · tw · dg`. -/
theorem generic {S : Subgroup SL2} (hd : ∀ z hz, dg z hz ∈ S) (ht : ∀ a b h, tw a b h ∈ S) (A : SL2)
    (h : ∀ i j, A.1 i j ≠ 0) : A ∈ S := by
  have dt := A.2
  rw [Matrix.det_fin_two] at dt
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (A.1 0 0 * A.1 1 1) (n := 2) two_pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-(A.1 0 1 * A.1 1 0)) (n := 2) two_pos
  have a0 : a ≠ 0 := fun e => mul_ne_zero (h 0 0) (h 1 1) (by rw [← ha, e]; simp)
  have b0 : b ≠ 0 := fun e => neg_ne_zero.2 (mul_ne_zero (h 0 1) (h 1 0)) (by rw [← hb, e]; simp)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (A.1 0 0 * A.1 0 1 / (a * b)) (n := 2) two_pos
  have z0 : z ≠ 0 := fun e => div_ne_zero (mul_ne_zero (h 0 0) (h 0 1)) (mul_ne_zero a0 b0)
    (by rw [← hz, e]; simp)
  have w0 : A.1 0 0 / (a * z) ≠ 0 := div_ne_zero (h 0 0) (mul_ne_zero a0 z0)
  have e : A = dg z z0 * tw a b (by rw [ha, hb]; linear_combination dt) * dg _ w0 := by
    have h00 := h 0 0
    have h01 := h 0 1
    rw [eq_div_iff (mul_ne_zero a0 b0)] at hz
    refine Subtype.ext ?_
    change A.1 = !![z, 0; 0, z⁻¹] * !![a, b; -b, a] * !![A.1 0 0 / (a * z), 0; 0, (A.1 0 0 / (a * z))⁻¹]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp; ring
    · field_simp; linear_combination -hz
    · field_simp
      have : A.1 0 1 * (A.1 1 0 * (a * z ^ 2) + b * A.1 0 0) = 0 := by
        have hb' : A.1 0 1 * A.1 1 0 = -b ^ 2 := by rw [hb]; ring
        linear_combination (a * z ^ 2) * hb' - b * hz
      have := (mul_eq_zero.1 this).resolve_left h01
      linear_combination this
    · field_simp; linear_combination (-z) * ha
  rw [e]
  exact S.mul_mem (S.mul_mem (hd _ _) (ht _ _ _)) (hd _ _)

theorem subgroup_top {S : Subgroup SL2} (hd : ∀ z hz, dg z hz ∈ S) (ht : ∀ a b h, tw a b h ∈ S) (A : SL2) :
    A ∈ S := by
  classical
  let bad : Finset ℂ := {0, -1, -(A.1 0 0) / A.1 0 1, -(A.1 0 0) / A.1 0 1 - 1, -(A.1 1 0) / A.1 1 1,
    -(A.1 1 0) / A.1 1 1 - 1}
  obtain ⟨x, hx⟩ := Infinite.exists_not_mem_finset bad
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
  have dt := A.2
  rw [Matrix.det_fin_two] at dt
  have x1' : x + 1 ≠ 0 := fun e => x1 (by linear_combination e)
  let g : SL2 := ⟨!![1, 1; x, x + 1], by rw [Matrix.det_fin_two]; simp⟩
  have hg : g ∈ S := generic hd ht g (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [g, x0, x1'])
  have row (p q : ℂ) (hpq : p ≠ 0 ∨ q ≠ 0) (y : ℂ) (hy : y ≠ -p / q) (hy0 : y ≠ 0) : p + q * y ≠ 0 := by
    intro e
    by_cases hq : q = 0
    · simp [hq] at e hpq; exact hpq e
    · exact hy (by field_simp; linear_combination e)
  have r0 : A.1 0 0 ≠ 0 ∨ A.1 0 1 ≠ 0 := by
    by_contra n; push_neg at n; rw [n.1, n.2] at dt; simp at dt
  have r1 : A.1 1 0 ≠ 0 ∨ A.1 1 1 ≠ 0 := by
    by_contra n; push_neg at n; rw [n.1, n.2] at dt; simp at dt
  have hAg : A * g ∈ S := generic hd ht _ (by
    intro i j
    have e : (A * g).1 = A.1 * !![1, 1; x, x + 1] := rfl
    rw [e]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact row _ _ r0 x x2 x0
    · exact row _ _ r0 (x + 1) (fun e => x3 (by linear_combination e)) x1'
    · exact row _ _ r1 x x4 x0
    · exact row _ _ r1 (x + 1) (fun e => x5 (by linear_combination e)) x1')
  have := S.mul_mem hAg (S.inv_mem hg)
  simpa using this

theorem circle_frequently : ∃ᶠ z : ℂ in 𝓝[≠] 1, ‖z‖ = 1 := by
  have hd : HasDerivAt (fun t : ℝ => cexp (t * I)) I 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
    simpa using this
  have t := hd.tendsto_nhdsNE I_ne_zero
  simp only [ofReal_zero, zero_mul, Complex.exp_zero] at t
  exact t.frequently (Eventually.frequently (Eventually.of_forall fun s => Complex.norm_exp_ofReal_mul_I s))

/-- A holomorphic function on `ℂ \ {0}` that is constant on the unit circle is constant. -/
theorem circle_const {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticOnNhd ℂ f {0}ᶜ) (h : ∀ z, ‖z‖ = 1 → f z = c) (z : ℂ)
    (hz : z ≠ 0) : f z = c :=
  hf.eqOn_of_preconnected_of_frequently_eq (g := fun _ => c) (z₀ := 1) analyticOnNhd_const
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected (by simp)
    (circle_frequently.mono h) hz

theorem curve_analytic (p : MvPolynomial (Fin 2 × Fin 2) ℂ) (M : ℂ → M2)
    (hM : ∀ i j, AnalyticOnNhd ℂ (fun z => M z i j) {0}ᶜ) :
    AnalyticOnNhd ℂ (fun z => p.eval fun i => M z i.1 i.2) {0}ᶜ := by
  have := AnalyticOnNhd.aeval_mvPolynomial (𝕜 := ℂ) (E := ℂ) (A := ℂ) (B := ℂ) (s := {0}ᶜ)
    (f := fun z (i : Fin 2 × Fin 2) => M z i.1 i.2) (fun i => hM i.1 i.2) p
  simp only [MvPolynomial.aeval_eq_eval] at this
  exact this

section Fixed

variable {L : Type} [AddCommGroup L] [Module ℂ L] {ρ : SL2 →* Module.End ℂ L} {V : L}

/-- A holomorphic curve of matrices that is unitary on the circle fixes `V`. -/
theorem curve_fixed (han : ∀ ℓ : L →ₗ[ℂ] ℂ, ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ,
      ∀ A : SL2, ℓ (ρ A V) = p.eval fun i => A.1 i.1 i.2)
    (h : ∀ A : SL2, A.1 ∈ unitary M2 → ρ A V = V) (M : ℂ → M2)
    (hM : ∀ i j, AnalyticOnNhd ℂ (fun z => M z i j) {0}ᶜ) (hdet : ∀ z, z ≠ 0 → (M z).det = 1)
    (hu : ∀ z, ‖z‖ = 1 → M z ∈ unitary M2) (z : ℂ) (hz : z ≠ 0) (A : SL2) (hA : A.1 = M z) : ρ A V = V := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  obtain ⟨p, hp⟩ := han ℓ
  have c := circle_const (c := ℓ V) (curve_analytic p M hM) (fun w hw => by
    have w0 : w ≠ 0 := fun e => by simp [e] at hw
    have e1 := hp ⟨M w, hdet w w0⟩
    have e2 := h ⟨M w, hdet w w0⟩ (hu w hw)
    rw [e2] at e1
    exact e1.symm) z hz
  have e := hp A
  rw [hA] at e
  rw [map_sub, sub_eq_zero, e]
  exact c

/-- The matrices that fix `V`. -/
def fixer (ρ : SL2 →* Module.End ℂ L) (V : L) : Subgroup SL2 where
  carrier := {A | ρ A V = V}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [map_mul, Module.End.mul_apply, hb, ha]
  one_mem' := by simp
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_setOf_eq] at ha ⊢
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul]; simp

theorem inv_circle {z : ℂ} (hz : ‖z‖ = 1) : (starRingEnd ℂ) z = z⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp

theorem unitary_dg (z : ℂ) (hz : ‖z‖ = 1) : !![z, 0; 0, z⁻¹] ∈ unitary M2 := by
  have z0 : z ≠ 0 := fun e => by simp [e] at hz
  have q := inv_circle hz
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, q, z0]

theorem unitary_tw (z : ℂ) (hz : ‖z‖ = 1) :
    !![(z + z⁻¹) / 2, (z - z⁻¹) / (2 * I); -((z - z⁻¹) / (2 * I)), (z + z⁻¹) / 2] ∈ unitary M2 := by
  have z0 : z ≠ 0 := fun e => by simp [e] at hz
  have q := inv_circle hz
  have c1 : (starRingEnd ℂ) ((z + z⁻¹) / 2) = (z + z⁻¹) / 2 := by
    simp only [map_div₀, map_add, map_inv₀, q, inv_inv, map_ofNat]; ring
  have c2 : (starRingEnd ℂ) ((z - z⁻¹) / (2 * I)) = (z - z⁻¹) / (2 * I) := by
    simp only [map_div₀, map_sub, map_mul, map_inv₀, q, inv_inv, map_ofNat, conj_I]
    rw [mul_neg, div_neg, ← neg_div]; ring
  have s : ((z + z⁻¹) / 2) ^ 2 + ((z - z⁻¹) / (2 * I)) ^ 2 = 1 := by
    rw [div_pow, div_pow, mul_pow, I_sq]; field_simp; ring
  rw [Matrix.mem_unitaryGroup_iff]
  generalize (z + z⁻¹) / 2 = a at c1 s ⊢
  generalize (z - z⁻¹) / (2 * I) = b at c2 s ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, c1, c2] <;> first | linear_combination s | ring1

theorem fixed_all (han : ∀ ℓ : L →ₗ[ℂ] ℂ, ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ,
      ∀ A : SL2, ℓ (ρ A V) = p.eval fun i => A.1 i.1 i.2)
    (h : ∀ A : SL2, A.1 ∈ unitary M2 → ρ A V = V) (A : SL2) : ρ A V = V := by
  have ii : AnalyticOnNhd ℂ (fun z : ℂ => z⁻¹) {0}ᶜ := analyticOnNhd_inv
  have i1 : AnalyticOnNhd ℂ (fun z : ℂ => z) {0}ᶜ := analyticOnNhd_id
  refine subgroup_top (S := fixer ρ V) (fun z hz => ?_) (fun a b hab => ?_) A
  · refine curve_fixed han h (fun z => !![z, 0; 0, z⁻¹]) (fun i j => ?_)
      (fun z hz => by simp [Matrix.det_fin_two, hz]) unitary_dg z hz _ rfl
    fin_cases i <;> fin_cases j
    · exact i1
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
    · exact ii
  · have m : (a + b * I) * (a - b * I) = 1 := by linear_combination hab - b ^ 2 * I_sq
    have w0 : a + b * I ≠ 0 := left_ne_zero_of_mul_eq_one m
    have wi : (a + b * I)⁻¹ = a - b * I := inv_eq_of_mul_eq_one_right m
    refine curve_fixed han h
      (fun z => !![(z + z⁻¹) / 2, (z - z⁻¹) / (2 * I); -((z - z⁻¹) / (2 * I)), (z + z⁻¹) / 2])
      (fun i j => ?_) (fun z hz => ?_) unitary_tw _ w0 _ ?_
    · have p1 : AnalyticOnNhd ℂ (fun z : ℂ => (z + z⁻¹) / 2) {0}ᶜ :=
        fun z hz => ((i1 z hz).add (ii z hz)).div analyticAt_const two_ne_zero
      have p2 : AnalyticOnNhd ℂ (fun z : ℂ => (z - z⁻¹) / (2 * I)) {0}ᶜ :=
        fun z hz => ((i1 z hz).sub (ii z hz)).div analyticAt_const (mul_ne_zero two_ne_zero I_ne_zero)
      fin_cases i <;> fin_cases j
      · exact p1
      · exact p2
      · exact p2.neg
      · exact p1
    · have s : ((z + z⁻¹) / 2) ^ 2 + ((z - z⁻¹) / (2 * I)) ^ 2 = 1 := by
        rw [div_pow, div_pow, mul_pow, I_sq]; field_simp; ring
      rw [Matrix.det_fin_two]
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, head_cons, empty_val', cons_val_fin_one,
        head_fin_const]
      linear_combination s
    · have a1 : (a + b * I + (a + b * I)⁻¹) / 2 = a := by rw [wi]; ring
      have b1 : (a + b * I - (a + b * I)⁻¹) / (2 * I) = b := by
        rw [wi, div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero)]; ring
      simp only [a1, b1]
      rfl

end Fixed

/-- A label fixed by all unitary pairs is a scalar. -/
theorem scalar_of_unitary {T : Theory} (hr : LabelRotations T) {V : T.L}
    (h : ∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → T.rot (A, B) V = V) (g : SL2 × SL2) :
    T.rot g V = V := by
  have one : (1 : SL2).1 ∈ unitary M2 := one_mem (unitary M2)
  have l := fixed_all (ρ := T.rot.comp (MonoidHom.inl SL2 SL2)) (V := V) (fun ℓ => by
    obtain ⟨p, hp⟩ := hr.rot_poly V ℓ
    refine ⟨p.bind₁ fun i => if i.1 then .X i.2 else .C ((1 : M2) i.2.1 i.2.2), fun A => ?_⟩
    refine (hp A 1).trans ?_
    rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁]
    congr 2; funext i; split_ifs <;> simp) (fun A hA => h A 1 hA one)
  have r := fixed_all (ρ := T.rot.comp (MonoidHom.inr SL2 SL2)) (V := V) (fun ℓ => by
    obtain ⟨p, hp⟩ := hr.rot_poly V ℓ
    refine ⟨p.bind₁ fun i => if i.1 then .C ((1 : M2) i.2.1 i.2.2) else .X i.2, fun B => ?_⟩
    refine (hp 1 B).trans ?_
    rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁]
    congr 2; funext i; split_ifs <;> simp) (fun B hB => h 1 B one hB)
  have e : g = (g.1, 1) * (1, g.2) := by ext <;> simp
  rw [e, map_mul, Module.End.mul_apply]
  exact (congrArg _ (r g.2)).trans (l g.1)

/-- Linear forms on a finite-dimensional space: if `m` vanishes on the common kernel of the maps `K i`, and
`K i (D j) → 0` for each `i`, then `m (D j) → 0`. -/
theorem kernel_limit {E L : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [AddCommGroup L]
    [Module ℂ L] {ι : Type} (K : ι → E →ₗ[ℂ] L) (m : E →ₗ[ℂ] ℂ) (hm : ∀ v, (∀ i, K i v = 0) → m v = 0)
    (D : ℕ → E) (hD : ∀ i, Small fun j => K i (D j)) : Tendsto (fun j => m (D j)) atTop (𝓝 0) := by
  let M : Submodule ℂ (Module.Dual ℂ E) :=
    { carrier := {f | Tendsto (fun j => f (D j)) atTop (𝓝 0)}
      add_mem' := fun {a b} ha hb => by simpa using Tendsto.add (Set.mem_setOf.1 ha) (Set.mem_setOf.1 hb)
      zero_mem' := by simp
      smul_mem' := fun c a ha => by simpa using Tendsto.const_mul c (Set.mem_setOf.1 ha) }
  have : m ∈ M.dualCoannihilator.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    refine fun v hv => hm v fun i => ?_
    rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro ℓ
    exact (Submodule.mem_dualCoannihilator _).1 hv (ℓ ∘ₗ K i) (hD i ℓ)
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at this
  exact this

/-! ## The constants `ξ`, `ξ_P` and the mean value in P -/

section Constants

variable {T : Theory} {ν : Word T.L → ℂ} {dom : List Test → Prop} {Q Z : Set E4}

theorem ok_partial {μ : Fin 4} {f g : Test} (h : Ok Q Z f g) : Ok Q Z (partialT μ f) g :=
  ⟨⟨partial_compact h.1.1, (partial_support μ f).trans h.1.2⟩, h.2.1,
    fun x hx => h.2.2 x (partial_support μ f hx)⟩

/-- A pair functional with zero total `Q̄_-` variation is constant on `φφ`. -/
theorem phi_constant (cp : ConstantPair) (hl : LabelClauses T) (ex : ∀ μ, ∃ W, T.der μ T.φ = T.δb 0 W)
    (hν : Rules T dom ν) (tot : ∀ l, dom (tests l) → varied (T.δb 0) ν [] l = 0)
    (hQ : IsOpen Q) (cQ : Convex ℝ Q) (nQ : Q.Nonempty) (hZ : IsClosed Z) (cZ : Z.Countable)
    (sZ : ∀ x, x ∈ Z ↔ -x ∈ Z) (hdom : ∀ f g, dom [f, g] ↔ Ok Q Z f g) :
    ∃ c : ℂ, ∀ f g, dom [f, g] → ν [(T.φ, f), (T.φ, g)] = c * (∫ x, f x) * ∫ x, g x := by
  have par : T.par T.φ = T.φ := (hl.multiplet.φ_scalar _).1
  have sym : ∀ {f g}, Ok Q Z f g → Ok Q Z g f := fun {f g} h => ⟨h.2.1, h.1, fun x hx y hy hz =>
    h.2.2 y hy x hx (by rw [sZ]; simpa using hz)⟩
  have swap : ∀ f g, Ok Q Z f g → ν [(T.φ, f), (T.φ, g)] = ν [(T.φ, g), (T.φ, f)] := fun f g h =>
    hν.even [] [] T.φ T.φ f g ((hdom f g).2 h) par
  have d1 : ∀ μ f g, Ok Q Z f g → ν [(T.φ, partialT μ f), (T.φ, g)] = 0 := fun μ f g h => by
    obtain ⟨W, hW⟩ := ex μ
    have a := hν.der [] [(T.φ, g)] T.φ μ f ((hdom f g).2 h)
    have t := tot [(W, f), (T.φ, g)] ((hdom f g).2 h)
    have z := hν.smul [(T.par W, f)] [] 0 0 g ((hdom f g).2 h)
    simp only [varied, List.nil_append, (hl.multiplet.chiral 0).1, add_zero, List.singleton_append,
      zero_smul, zero_mul] at a t z
    rw [z, add_zero, ← hW, a, neg_eq_zero] at t
    exact t
  have l1 : ∀ (c : ℂ) (f f' g : Test), Ok Q Z f g → Ok Q Z f' g →
      ν [(T.φ, c • f + f'), (T.φ, g)] = c * ν [(T.φ, f), (T.φ, g)] + ν [(T.φ, f'), (T.φ, g)] :=
    fun c f f' g h h' => hν.test [] [(T.φ, g)] T.φ c f f' ((hdom f g).2 h) ((hdom f' g).2 h')
  obtain ⟨c, hc⟩ := cp Q Z hQ cQ nQ hZ cZ (fun f g => ν [(T.φ, f), (T.φ, g)]) l1
    (fun c f g g' h h' => hν.test [(T.φ, f)] [] T.φ c g g' ((hdom f g).2 h) ((hdom f g').2 h'))
    (fun K L cK cL KQ LQ hKL => by
      have dm : ∀ f : Fin 2 → Test, (∀ j, tsupport (f j) ⊆ (![K, L] : Fin 2 → Set E4) j) →
          dom (List.ofFn f) := fun f hf => by
        have h0 : tsupport (f 0) ⊆ K := hf 0
        have h1 : tsupport (f 1) ⊆ L := hf 1
        have := (hdom (f 0) (f 1)).2 ⟨⟨cK.of_isClosed_subset (isClosed_tsupport _) h0, h0.trans KQ⟩,
          ⟨cL.of_isClosed_subset (isClosed_tsupport _) h1, h1.trans LQ⟩,
          fun x hx y hy => hKL x (h0 hx) y (h1 hy)⟩
        simpa [List.ofFn_succ] using this
      obtain ⟨C, S, h⟩ := hν.bound 2 ![T.φ, T.φ] ![K, L]
        (fun j => by fin_cases j; exacts [cK, cL]) dm
      refine ⟨C, S, fun f g hf hg => ?_⟩
      have := h ![f, g] (fun j => by fin_cases j; exacts [hf, hg])
      simpa [List.ofFn_succ, Fin.prod_univ_two] using this)
    (fun μ f g h => ⟨d1 μ f g h, (swap _ _ (sym (ok_partial (sym h)))).trans (d1 μ g f (sym h))⟩)
  exact ⟨c, fun f g h => hc f g ((hdom f g).1 h)⟩

/-- On separated supports in `ℝ⁴`. -/
theorem sepA_ok (f g : Test) : SepA [f, g] ↔ Ok Set.univ {0} f g := by
  simp only [SepA, Ok, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.pairwise_cons, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, Set.subset_univ,
    Set.mem_singleton_iff, sub_eq_zero, Set.disjoint_left]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, b, fun x hx y hy e => c hx (e ▸ hy)⟩
  · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, fun x hx hy => c x hx x hy rfl⟩

/-- The periods of the torus. -/
def periods (d : ℝ) : Set E4 := Set.range fun k : Fin 4 → ℤ => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => d * k μ

theorem apart_iff (d : ℝ) (x y : E4) : Apart d x y ↔ x - y ∉ periods d := by
  simp only [Apart, periods, Set.mem_range, not_exists]
  refine forall_congr' fun k => ?_
  rw [← not_forall, not_iff_not]
  constructor
  · intro h; ext μ; simp [h μ]
  · intro h μ
    have := congrFun (congrArg (WithLp.equiv 2 (Fin 4 → ℝ)) h) μ
    simp at this; linarith

theorem sepP_ok (d : ℝ) (f g : Test) : SepP d [f, g] ↔ Ok (cube d) (periods d) f g := by
  simp only [SepP, Ok, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.pairwise_cons, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, apart_iff]
  tauto

theorem periods_closed {d : ℝ} (hd : 0 < d) : IsClosed (periods d) := by
  have : periods d = ⋂ μ : Fin 4, {x : E4 | d⁻¹ * x μ ∈ Set.range ((↑) : ℤ → ℝ)} := by
    ext x
    simp only [periods, Set.mem_range, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨k, rfl⟩ μ; exact ⟨k μ, by simp [hd.ne']⟩
    · intro h
      choose k hk using h
      refine ⟨k, ?_⟩
      ext μ; simp [hk]
      field_simp
  rw [this]
  exact isClosed_iInter fun μ => Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)

theorem cube_open (d : ℝ) : IsOpen (cube d) := by
  have : cube d = ⋂ μ : Fin 4, {x : E4 | |x μ| < d} := by ext; simp [cube]
  rw [this]
  exact isOpen_iInter_of_finite fun μ => isOpen_lt (by fun_prop) continuous_const

theorem cube_convex (d : ℝ) : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb hab μ
  have := convex_Ioo (-d) d (abs_lt.1 (hx μ)) (abs_lt.1 (hy μ)) ha hb hab
  exact abs_lt.2 (by simpa using this)

/-! ### Radial profiles -/

/-- One on `s ‖x‖² ≤ 1`, zero on `s ‖x‖² ≥ 2`. -/
def bumpF (s : ℝ) (x : E4) : ℝ := Real.smoothTransition (2 - s * ‖x‖ ^ 2)

theorem bumpF_smooth (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bumpF s) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

theorem bumpF_support (s : ℝ) : tsupport (bumpF s) ⊆ {x | s * ‖x‖ ^ 2 ≤ 2} := by
  refine closure_minimal (fun x hx => ?_) (isClosed_le (by fun_prop) continuous_const)
  by_contra n
  exact hx (Real.smoothTransition.zero_of_nonpos (by simp only [Set.mem_setOf_eq, not_le] at n; linarith))

theorem bumpF_compact {s : ℝ} (hs : 0 < s) : HasCompactSupport (bumpF s) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (2 / s + 1)) fun x hx => ?_
  have h : s * ‖x‖ ^ 2 ≤ 2 := bumpF_support _ (subset_tsupport _ hx)
  have h2 : ‖x‖ ^ 2 ≤ 2 / s := by rw [le_div_iff₀ hs]; linarith
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg x, div_pos two_pos hs]

theorem bumpF_one {s : ℝ} {x : E4} (h : s * ‖x‖ ^ 2 ≤ 1) : bumpF s x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem exists_radial (f : E4 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (cf : HasCompactSupport f) (hr : ∀ x y, ‖x‖ = ‖y‖ → f x = f y)
    (h0 : 0 ≤ f) (x₀ : E4) (h1 : f x₀ ≠ 0) :
    ∃ χ : Test, HasCompactSupport χ ∧ tsupport χ ⊆ tsupport f ∧ Radial χ ∧ ∫ x, χ x = 1 := by
  have ip : 0 < ∫ x, f x := hf.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero cf h0 h1
  have cg : HasCompactSupport fun x => ((f x / ∫ y, f y : ℝ) : ℂ) :=
    cf.comp_left (g := fun t : ℝ => ((t / ∫ y, f y : ℝ) : ℂ)) (by simp)
  have dg : ContDiff ℝ (⊤ : ℕ∞) fun x => ((f x / ∫ y, f y : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (hf.div_const _)
  obtain ⟨χ, hχ⟩ : ∃ χ : Test, ∀ x, χ x = ((f x / ∫ y, f y : ℝ) : ℂ) :=
    ⟨cg.toSchwartzMap dg, fun _ => rfl⟩
  have e : (χ : E4 → ℂ) = fun x => ((f x / ∫ y, f y : ℝ) : ℂ) := funext hχ
  refine ⟨χ, by rw [e]; exact cg, closure_mono fun x hx => ?_, fun x y h => by rw [hχ, hχ, hr x y h], ?_⟩
  · intro z; exact hx (by rw [hχ, z]; simp)
  · simp only [hχ]
    have : ∫ x, ((f x / ∫ y, f y : ℝ) : ℂ) = ((∫ x, f x / ∫ y, f y : ℝ) : ℂ) := integral_ofReal
    rw [this, integral_div, div_self ip.ne', ofReal_one]

theorem exists_ball {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : Test, HasCompactSupport χ ∧ tsupport χ ⊆ {x | ‖x‖ ^ 2 ≤ ε} ∧ Radial χ ∧ ∫ x, χ x = 1 := by
  have hs : 0 < 2 / ε := by positivity
  obtain ⟨χ, c, s, r, i⟩ := exists_radial (bumpF (2 / ε)) (bumpF_smooth _) (bumpF_compact hs)
    (fun x y h => by simp only [bumpF, h]) (fun x => Real.smoothTransition.nonneg _) 0
    (by rw [bumpF_one (by simp)]; exact one_ne_zero)
  refine ⟨χ, c, s.trans ((bumpF_support _).trans fun x hx => ?_), r, i⟩
  simp only [Set.mem_setOf_eq] at hx ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hx; linarith

theorem exists_shell :
    ∃ χ : Test, HasCompactSupport χ ∧ tsupport χ ⊆ {x | 1 / 2 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 2} ∧ Radial χ ∧ ∫ x, χ x = 1 := by
  have c1 := bumpF_compact one_pos
  have nz : bumpF 1 (EuclideanSpace.single 0 (1 : ℝ)) * (1 - bumpF 2 (EuclideanSpace.single 0 (1 : ℝ))) ≠ 0 := by
    rw [bumpF_one (by simp), bumpF, Real.smoothTransition.zero_of_nonpos (by simp)]; simp
  obtain ⟨χ, c, s, r, i⟩ := exists_radial (fun x => bumpF 1 x * (1 - bumpF 2 x))
    ((bumpF_smooth 1).mul (contDiff_const.sub (bumpF_smooth 2))) c1.mul_right
    (fun x y h => by simp only [bumpF, h])
    (fun x => mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 (Real.smoothTransition.le_one _))) _ nz
  refine ⟨χ, c, s.trans (closure_minimal (fun x hx => ⟨?_, ?_⟩) ?_), r, i⟩
  · by_contra n
    push_neg at n
    exact hx (by beta_reduce; rw [bumpF_one (s := 2) (by linarith), sub_self, mul_zero])
  · by_contra n
    push_neg at n
    refine hx ?_
    beta_reduce
    rw [bumpF, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have cn : Continuous fun x : E4 => ‖x‖ ^ 2 := by fun_prop
    exact (isClosed_le continuous_const cn).inter (isClosed_le cn continuous_const)

theorem small_cube {d : ℝ} {x : E4} (h : ‖x‖ < d) : x ∈ cube d := fun μ =>
  (PiLp.norm_apply_le x μ).trans_lt h

theorem exists_unit {d : ℝ} (hd : 0 < d) :
    ∃ b : Test, HasCompactSupport b ∧ tsupport b ⊆ cube d ∧ ∫ x, b x = 1 := by
  obtain ⟨χ, c, s, -, i⟩ := exists_ball (ε := (d / 2) ^ 2) (by positivity)
  refine ⟨χ, c, fun x hx => small_cube ?_, i⟩
  have h : ‖x‖ ^ 2 ≤ (d / 2) ^ 2 := s hx
  have := abs_le_of_sq_le_sq h (by positivity)
  rw [abs_of_nonneg (norm_nonneg x)] at this; linarith

/-- The scaled profile exists, has the same integral, and its support is the scaled support. -/
theorem exists_scaled {r : ℝ} (hr : 0 < r) (z : E4) (χ : Test) : ∃ h : Test, Scaled r z χ h := by
  refine ⟨Deriv.tr z (Point.scale r⁻¹ (inv_ne_zero hr.ne') χ), fun y => ?_⟩
  rw [SchwartzMap.compSubConstCLM_apply, Point.scale_apply]
  simp

theorem scaled_integral {r : ℝ} (hr : 0 < r) {z : E4} {χ h : Test} (e : Scaled r z χ h) : ∫ x, h x = ∫ x, χ x := by
  have a : ∀ y, h y = (fun y => ((r ^ 4)⁻¹ : ℂ) * χ (r⁻¹ • y)) (y - z) := e
  simp only [a]
  rw [integral_sub_right_eq_self (fun y => ((r ^ 4)⁻¹ : ℂ) * χ (r⁻¹ • y)) z, integral_const_mul,
    Measure.integral_comp_smul volume (fun y => χ y) r⁻¹]
  have f : Module.finrank ℝ E4 = 4 := by simp
  rw [f, inv_pow, inv_inv, abs_of_pos (by positivity), ← Complex.coe_smul, smul_eq_mul, ← mul_assoc]
  push_cast
  rw [inv_mul_cancel₀ (by exact_mod_cast (pow_pos hr 4).ne'), one_mul]

theorem scaled_support {r : ℝ} {χ h : Test} (e : Scaled r 0 χ h) {x : E4}
    (hx : x ∈ tsupport h) : r⁻¹ • x ∈ tsupport χ := by
  have : tsupport h ⊆ (fun x : E4 => r⁻¹ • x) ⁻¹' tsupport χ := by
    refine closure_minimal (fun y hy => subset_tsupport _ ?_) ((isClosed_tsupport _).preimage (by fun_prop))
    intro z; exact hy (by rw [e, sub_zero, z, mul_zero])
  exact this hx

theorem scaled_compact {r : ℝ} (hr : 0 < r) {χ h : Test} (e : Scaled r 0 χ h) (c : HasCompactSupport χ) :
    HasCompactSupport h := by
  refine (c.isCompact.image (continuous_const_smul r)).of_isClosed_subset (isClosed_tsupport _) fun x hx =>
    ⟨_, scaled_support e hx, ?_⟩
  simp [smul_smul, hr.ne']

theorem sup_continuous (S : Finset (ℕ × ℕ)) :
    Continuous fun h : Test => S.sup (schwartzSeminormFamily ℂ E4 ℂ) h := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a S _ ih =>
    simp only [Finset.sup_insert, Seminorm.sup_apply]
    exact ((schwartz_withSeminorms ℂ E4 ℂ).continuous_seminorm a).max ih

/-- The mean value on the torus does not depend on the position. -/
theorem mean_constant (cp : ConstantPair) {d : ℝ} (hd : 0 < d) (hν : Rules T (SepP d) ν) (U : T.L) :
    ∃ c : ℂ, ∀ f : Test, HasCompactSupport f → tsupport f ⊆ cube d → ν [(U, f)] = c * ∫ x, f x := by
  have dm : ∀ f : Test, SepP d [f] ↔ HasCompactSupport f ∧ tsupport f ⊆ cube d := fun f => by simp [SepP]
  have O := cube_open d
  -- translations do not change the value, so derivatives have value zero
  have d0 : ∀ (μ : Fin 4) (f : Test), HasCompactSupport f → tsupport f ⊆ cube d → ν [(U, partialT μ f)] = 0 := by
    intro μ f cf sf
    obtain ⟨χ, cχ, sχ, χ1, -⟩ := Band.exists_cutoff cf O sf
    obtain ⟨O', hO', fO', O1⟩ := mem_nhdsSet_iff_exists.1 χ1
    let κ : Test →L[ℂ] Test := SchwartzMap.smulLeftCLM ℂ (χ : E4 → ℂ)
    have tg : (χ : E4 → ℂ).HasTemperateGrowth := χ.hasTemperateGrowth
    have hκ (h : Test) (x : E4) : κ h x = χ x * h x := SchwartzMap.smulLeftCLM_apply_apply tg h x
    have κs (h : Test) : tsupport (κ h) ⊆ tsupport χ := by
      refine closure_mono fun x hx => ?_
      intro z; exact hx (by rw [hκ, z, zero_mul])
    have κd (h : Test) : SepP d [κ h] :=
      (dm _).2 ⟨cχ.of_isClosed_subset (isClosed_tsupport _) (κs h), (κs h).trans sχ⟩
    have κ1 (h : Test) (hh : tsupport h ⊆ O') : κ h = h := by
      ext x
      rw [hκ]
      by_cases hx : x ∈ O'
      · rw [O1 hx, one_mul]
      · rw [image_eq_zero_of_nmem_tsupport fun q => hx (hh q), mul_zero]
    let L : Test →ₗ[ℂ] ℂ :=
      { toFun := fun h => ν [(U, κ h)]
        map_add' := fun a b => by
          have := hν.test [] [] U 1 (κ a) (κ b) (κd a) (κd b)
          simpa using this
        map_smul' := fun c a => by
          have z := hν.test [] [] U 1 (κ 0) (κ 0) (κd 0) (κd 0)
          have := hν.test [] [] U c (κ a) (κ 0) (κd a) (κd 0)
          simp only [map_zero, smul_zero, add_zero, List.nil_append, one_mul] at z this
          simp only [map_smul, RingHom.id_apply, smul_eq_mul]
          rw [this]; linear_combination -z }
    obtain ⟨C, S, hC⟩ := hν.bound 1 (fun _ => U) (fun _ => tsupport χ) (fun _ => cχ) (fun g hg =>
      by simpa using (dm (g 0)).2 ⟨cχ.of_isClosed_subset (isClosed_tsupport _) (hg 0), (hg 0).trans sχ⟩)
    obtain ⟨S', C', -, hS⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E4 ℂ)
      ((S.sup (schwartzSeminormFamily ℂ E4 ℂ)).comp κ.toLinearMap)
      ((sup_continuous S).comp κ.continuous)
    have bL (h : Test) : ‖L h‖ ≤ |C| * C' * S'.sup (schwartzSeminormFamily ℂ E4 ℂ) h := by
      have a := hC (fun _ => κ h) fun _ => κs h
      have b : S.sup (schwartzSeminormFamily ℂ E4 ℂ) (κ h) ≤ C' * S'.sup (schwartzSeminormFamily ℂ E4 ℂ) h := hS h
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.prod_univ_one] at a
      calc ‖L h‖ ≤ C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) (κ h) := a
        _ ≤ |C| * S.sup (schwartzSeminormFamily ℂ E4 ℂ) (κ h) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (apply_nonneg _ _)
        _ ≤ |C| * (C' * S'.sup (schwartzSeminormFamily ℂ E4 ℂ) h) := by gcongr
        _ = _ := by ring
    have der := Deriv.hasDerivAt_tr L S' _ bL f (EuclideanSpace.single μ 1)
    obtain ⟨ε, ε0, hε⟩ := cf.isCompact.exists_thickening_subset_open hO' fO'
    have const : (fun r : ℝ => L (Deriv.tr (r • EuclideanSpace.single μ 1) f)) =ᶠ[𝓝 0] fun _ => ν [(U, f)] := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ε0] with t ht
      have st : tsupport (Deriv.tr (t • EuclideanSpace.single μ (1 : ℝ)) f) ⊆ O' := by
        refine Set.Subset.trans (fun x hx => ?_) hε
        have hx' : x - t • EuclideanSpace.single μ (1 : ℝ) ∈ tsupport f := by
          have : tsupport (Deriv.tr (t • EuclideanSpace.single μ (1 : ℝ)) f) ⊆
              (fun x => x - t • EuclideanSpace.single μ (1 : ℝ)) ⁻¹' tsupport f :=
            closure_minimal (fun y hy => subset_tsupport _ hy) ((isClosed_tsupport _).preimage (by fun_prop))
          exact this hx
        rw [Metric.mem_thickening_iff]
        refine ⟨_, hx', ?_⟩
        rw [dist_eq_norm]
        simpa [norm_smul] using ht
      change ν [(U, κ _)] = _
      rw [κ1 _ st]
      refine hν.translate (t • EuclideanSpace.single μ 1) [(U, f)] _ ?_ ((dm f).2 ⟨cf, sf⟩) ?_
      · simp
      · have := κd (Deriv.tr (t • EuclideanSpace.single μ (1 : ℝ)) f)
        rw [κ1 _ st] at this; exact this
    have z := der.unique ((hasDerivAt_const (0 : ℝ) (ν [(U, f)])).congr_of_eventuallyEq const)
    have e : Deriv.tr 0 f = f := Deriv.tr_zero f
    have eq : L (∂_{EuclideanSpace.single μ (1 : ℝ)} f) = ν [(U, partialT μ f)] := by
      have : (∂_{EuclideanSpace.single μ (1 : ℝ)} f) = partialT μ f := by ext x; rfl
      rw [this]
      change ν [(U, κ _)] = _
      rw [κ1 _ ((partial_support μ f).trans fO')]
    rw [← eq]; simpa using z
  obtain ⟨c, hc⟩ := cp (cube d) ∅ O (cube_convex d) ⟨0, fun μ => by simpa using hd⟩ isClosed_empty
    Set.countable_empty (fun f g => ν [(U, f)] * ∫ x, g x)
    (fun c f f' g h h' => by
      have := hν.test [] [] U c f f' ((dm f).2 h.1) ((dm f').2 h'.1)
      simp only [List.nil_append] at this
      beta_reduce; rw [this]; ring)
    (fun c f g g' h h' => by
      have : ∫ x, (c • g + g') x = c * (∫ x, g x) + ∫ x, g' x := by
        simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul]
        rw [integral_add (g.integrable.const_mul c) g'.integrable, integral_const_mul]
      beta_reduce; rw [this]; ring)
    (fun K L cK cL KQ LQ _ => by
      obtain ⟨C, S, hC⟩ := hν.bound 1 (fun _ => U) (fun _ => K) (fun _ => cK) (fun g hg =>
        by simpa using (dm (g 0)).2 ⟨cK.of_isClosed_subset (isClosed_tsupport _) (hg 0), (hg 0).trans KQ⟩)
      refine ⟨|C| * (volume L).toReal, insert (0, 0) S, fun f g hf hg => ?_⟩
      have a := hC (fun _ => f) fun _ => hf
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.prod_univ_one] at a
      have p0 : schwartzSeminormFamily ℂ E4 ℂ (0, 0) ≤ (insert (0, 0) S).sup (schwartzSeminormFamily ℂ E4 ℂ) :=
        Finset.le_sup (f := schwartzSeminormFamily ℂ E4 ℂ) (Finset.mem_insert_self _ _)
      have pS : S.sup (schwartzSeminormFamily ℂ E4 ℂ) ≤ (insert (0, 0) S).sup (schwartzSeminormFamily ℂ E4 ℂ) :=
        Finset.sup_mono (Finset.subset_insert _ _)
      have ig : ‖∫ x, g x‖ ≤ (insert (0, 0) S).sup (schwartzSeminormFamily ℂ E4 ℂ) g * (volume L).toReal := by
        have : ∫ x, g x = ∫ x in L, g x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          exact fun x hx => image_eq_zero_of_nmem_tsupport fun q => hx (hg q)
        rw [this]
        refine norm_setIntegral_le_of_norm_le_const cL.measure_lt_top fun x _ => ?_
        exact (SchwartzMap.norm_le_seminorm ℂ g x).trans (p0 g)
      rw [norm_mul]
      calc _ ≤ (|C| * (insert (0, 0) S).sup (schwartzSeminormFamily ℂ E4 ℂ) f) *
            ((insert (0, 0) S).sup (schwartzSeminormFamily ℂ E4 ℂ) g * (volume L).toReal) := by
            refine mul_le_mul (a.trans ?_) ig (norm_nonneg _) (by positivity)
            exact mul_le_mul (le_abs_self C) (pS f) (apply_nonneg _ _) (abs_nonneg _)
        _ = _ := by ring)
    (fun μ f g h => ⟨by beta_reduce; rw [d0 μ f h.1.1 h.1.2, zero_mul], by
      have := integral_der g (partialT μ g) (EuclideanSpace.single μ 1) fun x => rfl
      beta_reduce; rw [this, mul_zero]⟩)
  obtain ⟨b, cb, sb, b1⟩ := exists_unit hd
  refine ⟨c, fun f cf sf => ?_⟩
  have := hc f b ⟨⟨cf, sf⟩, ⟨cb, sb⟩, fun _ _ _ _ => id⟩
  simpa [b1] using this

end Constants

/-! ## The glue -/

/-- Two tests of integral one with ordered times. -/
theorem exists_ordered : ∃ f g : Test, TimeOrdered ![f, g] ∧ ∫ x, f x = 1 ∧ ∫ x, g x = 1 := by
  obtain ⟨b, cb, sb, b1⟩ := exists_unit (d := 1) one_pos
  let v : E4 := EuclideanSpace.single 0 2
  have sup : ∀ x ∈ tsupport (Deriv.tr v b), x - v ∈ tsupport b := by
    have : tsupport (Deriv.tr v b) ⊆ (fun x => x - v) ⁻¹' tsupport b :=
      closure_minimal (fun y hy => subset_tsupport _ hy) ((isClosed_tsupport _).preimage (by fun_prop))
    exact fun x hx => this hx
  refine ⟨b, Deriv.tr v b, ⟨fun j => ?_, fun i j hij x hx y hy => ?_⟩, b1, ?_⟩
  · fin_cases j
    · exact cb
    · exact cb.comp_homeomorph (Homeomorph.subRight v)
  · fin_cases i <;> fin_cases j <;> simp at hij hx hy
    have h1 := abs_lt.1 (sb hx 0)
    have h2 := abs_lt.1 (sb (sup y hy) 0)
    simp [v] at h2
    linarith [h1.2, h2.1]
  · rw [← b1]; exact integral_sub_right_eq_self (fun x => b x) v

/-- The scaled profiles are separated on the torus when the scale is small. -/
theorem scaled_sepP {d r : ℝ} (hr : 0 < r) (hd : r < d / 4) {χ₁ χ₂ h₁ h₂ : Test} (c1 : HasCompactSupport χ₁)
    (c2 : HasCompactSupport χ₂) (s1 : tsupport χ₁ ⊆ {x | ‖x‖ ^ 2 ≤ 1 / 4})
    (s2 : tsupport χ₂ ⊆ {x | 1 / 2 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 2}) (e1 : Scaled r 0 χ₁ h₁) (e2 : Scaled r 0 χ₂ h₂) :
    SepP d [h₁, h₂] ∧ SepA [h₁, h₂] := by
  have n1 : ∀ x ∈ tsupport h₁, ‖r⁻¹ • x‖ ≤ 1 / 2 ∧ ‖x‖ ≤ r / 2 := fun x hx => by
    have a : ‖r⁻¹ • x‖ ^ 2 ≤ 1 / 4 := s1 (scaled_support e1 hx)
    have b : ‖r⁻¹ • x‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (r⁻¹ • x)]
    refine ⟨b, ?_⟩
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr] at b
    linarith
  have n2 : ∀ x ∈ tsupport h₂, 1 / 2 ≤ ‖r⁻¹ • x‖ ^ 2 ∧ ‖x‖ ≤ 3 / 2 * r := fun x hx => by
    have a : 1 / 2 ≤ ‖r⁻¹ • x‖ ^ 2 ∧ ‖r⁻¹ • x‖ ^ 2 ≤ 2 := s2 (scaled_support e2 hx)
    have b : ‖r⁻¹ • x‖ ≤ 3 / 2 := by nlinarith [norm_nonneg (r⁻¹ • x), a.2]
    refine ⟨a.1, ?_⟩
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr] at b
    linarith
  have ne : ∀ x ∈ tsupport h₁, ∀ y ∈ tsupport h₂, x ≠ y := by
    rintro x hx _ hy rfl
    have := (n1 x hx).1; have := (n2 x hy).1
    nlinarith [norm_nonneg (r⁻¹ • x)]
  have k1 := scaled_compact hr e1 c1
  have k2 := scaled_compact hr e2 c2
  refine ⟨(sepP_ok d h₁ h₂).2 ⟨⟨k1, fun x hx => small_cube ?_⟩, ⟨k2, fun x hx => small_cube ?_⟩, ?_⟩,
    (sepA_ok h₁ h₂).2 ⟨⟨k1, Set.subset_univ _⟩, ⟨k2, Set.subset_univ _⟩, fun x hx y hy h => ne x hx y hy (sub_eq_zero.1 h)⟩⟩
  · linarith [(n1 x hx).2]
  · linarith [(n2 x hx).2]
  · rintro x hx y hy ⟨k, hk⟩
    have d0 : 0 < d := by linarith
    have comp : ∀ μ, x μ - y μ = d * k μ := fun μ => by
      have := congrFun (congrArg (WithLp.equiv 2 (Fin 4 → ℝ)) hk) μ
      simpa using this.symm
    have k0 : ∀ μ, k μ = 0 := fun μ => by
      by_contra n
      have : (1 : ℝ) ≤ |(k μ : ℝ)| := by exact_mod_cast Int.one_le_abs n
      have a : |x μ - y μ| = d * |(k μ : ℝ)| := by rw [comp, abs_mul, abs_of_pos d0]
      have b : |x μ - y μ| ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) μ
      have c := norm_sub_le x y
      nlinarith [(n1 x hx).2, (n2 y hy).2]
    refine ne x hx y hy ?_
    ext μ
    have := comp μ
    rw [k0 μ] at this; simp at this; linarith

/-- **`AuxiliaryTransfer` from its leaves.** -/
theorem auxiliaryTransfer_of_leaves (cp : ConstantPair) (lw : LocalWard) (ts : TorusSum) (sl : ShellLimit) :
    AuxiliaryTransfer := by
  intro T hl _ ω ν ch d r hd hr hr0 vac rules per common ξ hξ
  have ex := der_exact hl vac
  have ward := lw T ω ν ch d r ⟨hl, hd, hr, hr0, vac, rules, per, common⟩
  have totP := ts T d ν _ _ hd rules per (vac.fluxb 0).odd (δb_odd vac) (vac.fluxb 0).conserved ward
  obtain ⟨ξP, hP⟩ := phi_constant (Q := cube d) (Z := periods d) cp hl ex rules totP (cube_open d) (cube_convex d)
    ⟨0, fun μ => by simpa using hd⟩ (periods_closed hd) (Set.countable_range _)
    (fun x => by
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨-k, by ext μ; simp⟩
      · rintro ⟨k, hk⟩; exact ⟨-k, by rw [← neg_neg x, ← hk]; ext μ; simp⟩) (sepP_ok d)
  obtain ⟨c, hA⟩ := phi_constant (Q := Set.univ) (Z := {0}) cp hl ex vac.rules (vac.fluxb 0).total isOpen_univ
    convex_univ Set.univ_nonempty isClosed_singleton (Set.countable_singleton _) (fun x => by simp) sepA_ok
  have cξ : c = ξ := by
    obtain ⟨f, g, h, f1, g1⟩ := exists_ordered
    have a := hA f g (by simpa using TimeOrdered.sepA h)
    rw [hξ f g h, f1, g1] at a
    simpa using a.symm
  subst cξ
  suffices h : ξP = c by subst h; exact hP
  -- the profiles
  obtain ⟨χ₁, c1, s1, r1, i1⟩ := exists_ball (ε := 1 / 4) (by norm_num)
  obtain ⟨χ₂, c2, s2, r2, i2⟩ := exists_shell
  obtain ⟨ψ, c3, s3, r3, i3⟩ := exists_ball (ε := 1) one_pos
  have sep : SepA [χ₁, χ₂] := (sepA_ok χ₁ χ₂).2 ⟨⟨c1, Set.subset_univ _⟩, ⟨c2, Set.subset_univ _⟩, fun x hx y hy h => by
    rw [Set.mem_singleton_iff, sub_eq_zero] at h
    have a : ‖x‖ ^ 2 ≤ 1 / 4 := s1 hx
    have b : 1 / 2 ≤ ‖y‖ ^ 2 := (s2 hy).1
    rw [h] at a; linarith⟩
  have par : T.par T.φ = T.φ := (hl.multiplet.φ_scalar _).1
  obtain ⟨D, hD, est⟩ := common 6 6 12 (by decide) T.φ hl.multiplet.φ_dim.1 T.φ hl.multiplet.φ_dim.1 (.inl par) (.inl par)
    χ₁ χ₂ ψ sep c3 r3 i3
  have ee : (((12 : ℕ) : ℝ) + 2 - (6 : ℕ) - (6 : ℕ)) / 2 - 1 / 10 = 9 / 10 := by norm_num
  rw [ee] at est
  obtain ⟨sr, sc, sδ⟩ := sl T ω ch hl vac r hr hr0 χ₁ χ₂ ψ sep c3 r1 r2 r3 i3 D hD
    fun h₁ h₂ e a1 a2 a3 l K cK hs hK => (est h₁ h₂ e a1 a2 a3 l K cK).1 hs hK
  -- the mean value on the torus
  obtain ⟨b, cb, sb, b1⟩ := exists_unit hd
  have db : SepP d [b] := by simp [SepP, cb, sb]
  let m : T.L →ₗ[ℂ] ℂ :=
    { toFun := fun U => ν [(U, b)]
      map_add' := fun U V => by simpa using rules.label [] [] U V 1 b db
      map_smul' := fun k U => by simpa using rules.smul [] [] U k b db }
  have mean : ∀ U (f : Test), HasCompactSupport f → tsupport f ⊆ cube d → ν [(U, f)] = m U * ∫ x, f x := fun U f cf sf => by
    obtain ⟨k, hk⟩ := mean_constant cp hd rules U
    have : m U = k := by change ν [(U, b)] = k; rw [hk b cb sb, b1, mul_one]
    rw [hk f cf sf, this]
  have mδ : ∀ Y, m (T.δb 0 Y) = 0 := fun Y => by
    have := totP [(Y, b)] db
    simpa [varied] using this
  haveI := hl.spaces.dim_finite 12
  let ι := Option (Option {p : SL2 × SL2 // p.1.1 ∈ unitary M2 ∧ p.2.1 ∈ unitary M2})
  let K : ι → T.dim 12 →ₗ[ℂ] T.L := fun i => (match i with
    | none => T.δb 0
    | some none => ch - 1
    | some (some p) => T.rot p.1 - 1) ∘ₗ (T.dim 12).subtype
  have lim : Tendsto (fun j => m (D j)) atTop (𝓝 0) := by
    refine kernel_limit K (m ∘ₗ (T.dim 12).subtype) (fun v hv => ?_) (fun j => ⟨D j, hD j⟩) (fun i => ?_)
    · have h0 : T.δb 0 (v : T.L) = 0 := hv none
      have h1 : ch (v : T.L) = v := sub_eq_zero.1 (hv (some none))
      have h2 : ∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → T.rot (A, B) (v : T.L) = v :=
        fun A B hA hB => sub_eq_zero.1 (hv (some (some ⟨(A, B), hA, hB⟩)))
      obtain ⟨Y, -, hY⟩ := vac.four.exact v v.2 (scalar_of_unitary hl.rotations h2) h1 h0
      change m (v : T.L) = 0
      rw [hY, mδ]
    · match i with
      | none => exact sδ
      | some none => exact sc
      | some (some p) => exact sr p.1.1 p.1.2 p.2.1 p.2.2
  -- the expansion at the origin
  choose h₁ q1 using fun (j : ℕ) (z : E4) => exists_scaled (hr j) z χ₁
  choose h₂ q2 using fun (j : ℕ) (z : E4) => exists_scaled (hr j) z χ₂
  choose e q3 using fun (j : ℕ) (z : E4) => exists_scaled (hr j) z ψ
  obtain ⟨C, hC⟩ := (est h₁ h₂ e q1 q2 q3 [] {0} isCompact_singleton).2 (by simp [SepP, tests])
    (by rintro _ rfl; exact fun μ => by simpa using hd) (by simp [tests])
  have rp : Tendsto (fun j => C * r j ^ (9 / 10 : ℝ)) atTop (𝓝 0) := by
    have := (hr0.rpow_const (p := (9 / 10 : ℝ)) (.inr (by norm_num))).const_mul C
    simpa [Real.zero_rpow (by norm_num : (9 / 10 : ℝ) ≠ 0)] using this
  have near : Tendsto (fun j => ξP - c - m (D j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ rp
    have small : ∀ᶠ j in atTop, r j < min (d / 4) (d / 4) := by
      refine hr0.eventually (gt_mem_nhds ?_); simp; linarith
    have ball : ∀ᶠ j in atTop, HasCompactSupport (e j 0) ∧ tsupport (e j 0) ⊆ cube d := by
      filter_upwards [small] with j hj
      refine ⟨scaled_compact (hr j) (q3 j 0) c3, fun x hx => small_cube ?_⟩
      have a : ‖(r j)⁻¹ • x‖ ^ 2 ≤ 1 := s3 (scaled_support (q3 j 0) hx)
      have b : ‖(r j)⁻¹ • x‖ ≤ 1 := by nlinarith [norm_nonneg ((r j)⁻¹ • x)]
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hr j), inv_mul_le_iff₀ (hr j)] at b
      have := hj.trans_le (min_le_left _ _)
      linarith
    filter_upwards [hC, small, ball] with j h hj hb
    have sp := scaled_sepP (hr j) (by simpa using hj) c1 c2 s1 s2 (q1 j 0) (q2 j 0)
    have := h 0 rfl
    rw [hP _ _ sp.1, hA _ _ sp.2, rules.one, mean _ _ hb.1 hb.2, scaled_integral (hr j) (q1 j 0),
      scaled_integral (hr j) (q2 j 0), scaled_integral (hr j) (q3 j 0), i1, i2, i3] at this
    simpa using this
  have := near.add lim
  simp only [sub_add_cancel, add_zero] at this
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds this)

end LatticeDag.Xi
