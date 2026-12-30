import LatticeDag.XiSymmetry

/-!
# Label identities from the flux identity

`ω` is a functional on separated words that obeys the local rules, separates labels and is centered (`Local`). Every limit of the
words of A is one (`local_of_limit` in `WardLeaves.lean`). If the flux of a current around a field is a variation of the field
(`Xi.Ward`), then identities for the variations follow from identities for the currents. There is no lattice and no leaf here.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.WardLabels

open LatticeDag.Xi

variable {T : Theory}

/-- What is used of a limit of the words of A. -/
structure Local (T : Theory) (ω : Word T.L → ℂ) : Prop where
  rules : Rules T SepA ω
  sep : ∀ V : T.L, V ≠ 0 → ∃ (g : Test) (l : Word T.L), SepA (tests ((V, g) :: l)) ∧ ω ((V, g) :: l) ≠ 0
  single : ∀ (V : T.L) (f : Test), HasCompactSupport f → ω [(V, f)] = 0
  rotate : ∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ l l' : Word T.L,
    List.Forall₂ (fun p q => q.1 = T.rot (A, B) p.1 ∧ ∀ x x', euc x' = A.1 * euc x * B.1ᵀ → q.2 x' = p.2 x) l l' →
      SepA (tests l) → ω l' = ω l

/-- `F` is one near the support of `g`. -/
def Cut (g F : Test) : Prop := HasCompactSupport F ∧ ∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, F x = 1

theorem sepA_cons {f : Test} {l : List Test} :
    SepA (f :: l) ↔ HasCompactSupport f ∧ (∀ f' ∈ l, Disjoint (tsupport f) (tsupport f')) ∧ SepA l := by
  simp only [SepA, List.forall_mem_cons, List.pairwise_cons]; tauto

/-- A cutoff function inside an open set. -/
theorem cut_in (g : Test) (hg : HasCompactSupport g) {W : Set E4} (hW : IsOpen W) (h : tsupport g ⊆ W) :
    ∃ F, Cut g F ∧ tsupport F ⊆ W := by
  obtain ⟨F, c, s, o, -⟩ := GoT.Band.exists_cutoff hg.isCompact hW h
  exact ⟨F, ⟨c, by
    obtain ⟨O, hO, k, z⟩ := eventually_nhdsSet_iff_exists.1 o
    exact ⟨O, hO, k, z⟩⟩, s⟩

/-- The complement of the supports of a list. -/
theorem away_open (l : List Test) : IsOpen {x | ∀ f ∈ l, x ∉ tsupport f} := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons, Set.setOf_and]
    exact (isClosed_tsupport _).isOpen_compl.inter ih

theorem cut_away {g : Test} {l : List Test} (h : SepA (g :: l)) :
    ∃ F, Cut g F ∧ ∀ f ∈ l, Disjoint (tsupport F) (tsupport f) := by
  obtain ⟨a, b, c⟩ := sepA_cons.1 h
  obtain ⟨F, k, s⟩ := cut_in g a (away_open l) fun x hx f hf => Set.disjoint_left.1 (b f hf) hx
  exact ⟨F, k, fun f hf => Set.disjoint_left.2 fun x hx => s hx f hf⟩

/-- The shell of a cutoff is away from the field. -/
theorem Cut.shell {g F : Test} (h : Cut g F) (μ : Fin 4) : Disjoint (tsupport (partialT μ F)) (tsupport g) := by
  obtain ⟨-, O, hO, s, one⟩ := h
  exact (partial_away hO one).mono_right s

theorem Cut.compact {g F : Test} (h : Cut g F) (μ : Fin 4) : HasCompactSupport (partialT μ F) :=
  h.1.of_isClosed_subset (isClosed_tsupport _) (partial_support μ F)

theorem tsupport_sum (f g : Test) : tsupport (f + g : Test) ⊆ tsupport f ∪ tsupport g :=
  closure_minimal ((support_add (f : E4 → ℂ) g).trans (Set.union_subset_union subset_closure subset_closure))
    ((isClosed_tsupport _).union (isClosed_tsupport _))

theorem partial_add (μ : Fin 4) (f g : Test) : partialT μ (f + g) = partialT μ f + partialT μ g := map_add _ _ _
theorem partial_smul (μ : Fin 4) (c : ℂ) (f : Test) : partialT μ (c • f) = c • partialT μ f := map_smul _ _ _

theorem partial_comm (μ ν : Fin 4) (f : Test) : partialT μ (partialT ν f) = partialT ν (partialT μ f) :=
  GoT.Deriv.ld_comm _ _ f

section
variable {ω : Word T.L → ℂ} (L : Local T ω)
include L

/-- Labels are equal if they agree in all words. -/
theorem ext {V W : T.L} (h : ∀ g l, SepA (tests ((V, g) :: l)) → ω ((V, g) :: l) = ω ((W, g) :: l)) : V = W := by
  by_contra n
  obtain ⟨g, l, s, ne⟩ := L.sep (V - W) (sub_ne_zero.2 n)
  have e := L.rules.label [] l W (V - W) 1 g s
  simp only [List.nil_append, one_smul, one_mul, add_sub_cancel] at e
  rw [h g l s] at e
  exact ne (by linear_combination -e)

theorem w_add {V W : T.L} {g : Test} {l : Word T.L} (s : SepA (g :: tests l)) :
    ω ((V + W, g) :: l) = ω ((V, g) :: l) + ω ((W, g) :: l) := by
  simpa using L.rules.label [] l V W 1 g s

theorem w_zero {g : Test} {l : Word T.L} (s : SepA (g :: tests l)) : ω ((0, g) :: l) = 0 := by
  have := w_add L (V := 0) (W := 0) s
  rw [add_zero] at this
  linear_combination -this

theorem w_smul {V : T.L} (c : ℂ) {g : Test} {l : Word T.L} (s : SepA (g :: tests l)) :
    ω ((c • V, g) :: l) = c * ω ((V, g) :: l) := by
  have := L.rules.label [] l V 0 c g s
  simp only [List.nil_append, add_zero] at this
  rw [this, w_zero L s, add_zero]

theorem w_sum {ι : Type*} (s : Finset ι) (V : ι → T.L) {g : Test} {l : Word T.L} (h : SepA (g :: tests l)) :
    ω ((∑ i ∈ s, V i, g) :: l) = ∑ i ∈ s, ω ((V i, g) :: l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w_zero L h
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, w_add L h, ih]

theorem w_der {V : T.L} (μ : Fin 4) {g : Test} {l : Word T.L} (s : SepA (g :: tests l)) :
    ω ((T.der μ V, g) :: l) = -ω ((V, partialT μ g) :: l) := L.rules.der [] l V μ g s

omit L in
theorem sep_partial {g : Test} {l : List Test} (μ : Fin 4) (s : SepA (g :: l)) : SepA (partialT μ g :: l) := by
  obtain ⟨a, b, c⟩ := sepA_cons.1 s
  exact sepA_cons.2 ⟨a.of_isClosed_subset (isClosed_tsupport _) (partial_support μ g),
    fun f hf => (b f hf).mono_left (partial_support μ g), c⟩

omit L in
/-- The word of the flux is separated. -/
theorem sep_flux {g F : Test} {l : List Test} (s : SepA (g :: l)) (c : Cut g F)
    (d : ∀ f ∈ l, Disjoint (tsupport F) (tsupport f)) (μ : Fin 4) : SepA (partialT μ F :: g :: l) := by
  refine sepA_cons.2 ⟨c.compact μ, fun f hf => ?_, s⟩
  rcases List.mem_cons.1 hf with rfl | hf
  · exact c.shell μ
  · exact (d f hf).mono_left (partial_support μ F)

/-- Derivatives commute. -/
theorem der_der (μ ν : Fin 4) (V : T.L) : T.der μ (T.der ν V) = T.der ν (T.der μ V) :=
  ext L fun g l s => by
    rw [w_der L μ s, w_der L ν (sep_partial μ s), w_der L ν s, w_der L μ (sep_partial ν s), partial_comm]

/-- An odd field passes a homogeneous field. -/
theorem pass (l₁ l₂ : Word T.L) {X V : T.L} {e : ℂ} (hX : T.par X = -X) (hV : T.par V = e • V) (he : e = 1 ∨ e = -1)
    {f g : Test} (s : SepA (tests (l₁ ++ (X, f) :: (V, g) :: l₂))) :
    ω (l₁ ++ (X, f) :: (V, g) :: l₂) = e * ω (l₁ ++ (V, g) :: (X, f) :: l₂) := by
  rcases he with rfl | rfl
  · have s' : SepA (tests (l₁ ++ (V, g) :: (X, f) :: l₂)) := by
      have p : (tests (l₁ ++ (X, f) :: (V, g) :: l₂)).Perm (tests (l₁ ++ (V, g) :: (X, f) :: l₂)) :=
        (List.Perm.append_left _ (List.Perm.swap _ _ _)).map _
      refine ⟨fun f hf => s.1 f (p.mem_iff.2 hf), (p.pairwise_iff ?_).1 s.2⟩
      exact fun {x y} h => h.symm
    rw [one_mul, L.rules.even l₁ l₂ V X g f s' (by rw [hV, one_smul])]
  · rw [L.rules.odd l₁ l₂ X V f g s hX (by rw [hV, neg_one_smul]), neg_one_mul]

/-! ## Conservation -/

/-- A current with a flux identity is conserved. -/
theorem conserved {J : Fin 4 → T.L} {δ : Module.End ℂ T.L} (w : Ward T ω J δ) : ∑ μ, T.der μ (J μ) = 0 := by
  refine ext L fun h l s => ?_
  rw [w_zero L s, w_sum L _ _ s]
  simp only [w_der L _ s, Finset.sum_neg_distrib, neg_eq_zero]
  obtain ⟨hc, hd, hl⟩ := sepA_cons.1 s
  match l with
  | [] => exact Finset.sum_eq_zero fun μ _ => L.single _ _ (hc.of_isClosed_subset (isClosed_tsupport _) (partial_support μ h))
  | (V, g) :: l =>
    obtain ⟨F, ⟨cF, O, hO, sO, one⟩, dF⟩ := cut_away (g := g) (l := tests l) hl
    have dg : Disjoint (tsupport h) (tsupport g) := hd g (by simp [tests])
    have cut' : Cut g (F + h) := by
      refine ⟨cF.add hc, O ∩ (tsupport h)ᶜ, hO.inter (isClosed_tsupport _).isOpen_compl,
        fun x hx => ⟨sO hx, Set.disjoint_right.1 dg hx⟩, fun x hx => ?_⟩
      rw [SchwartzMap.add_apply, one x hx.1, image_eq_zero_of_nmem_tsupport hx.2, add_zero]
    have d' : ∀ f ∈ tests l, Disjoint (tsupport (F + h)) (tsupport f) := fun f hf =>
      ((dF f hf).union_left (hd f (by simp only [tests, List.map_cons, List.mem_cons]; exact Or.inr hf))).mono_left
        (tsupport_sum F h)
    have a := w V g F l hl cF ⟨O, hO, sO, one⟩ dF
    have b := w V g (F + h) l hl cut'.1 cut'.2 d'
    rw [← a, ← sub_eq_zero, ← Finset.sum_sub_distrib] at b
    rw [← b]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have s1 := sep_flux hl ⟨cF, O, hO, sO, one⟩ dF μ
    have e := L.rules.test [] ((V, g) :: l) (J μ) 1 (partialT μ F) (partialT μ h) s1 (sep_partial μ s)
    simp only [List.nil_append, one_smul, one_mul] at e
    rw [partial_add, e, add_sub_cancel_left]

/-- The variation commutes with derivatives. -/
theorem var_der {J : Fin 4 → T.L} {δ : Module.End ℂ T.L} (w : Ward T ω J δ) (ν : Fin 4) (V : T.L) :
    δ (T.der ν V) = T.der ν (δ V) := by
  refine ext L fun g l s => ?_
  replace s : SepA (g :: tests l) := s
  obtain ⟨F, c, d⟩ := cut_away s
  have c' : Cut (partialT ν g) F := ⟨c.1, c.2.imp fun O h => ⟨h.1, (partial_support ν g).trans h.2.1, h.2.2⟩⟩
  rw [w_der L ν s, ← w _ g F l s c.1 c.2 d, ← w V (partialT ν g) F l (sep_partial ν s) c'.1 c'.2 d, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ => L.rules.der [(J μ, partialT μ F)] l V ν g (sep_flux s c d μ)

/-! ## Fluxes of improvements -/

/-- The flux of `∑ ∂_ρ A_{ρμ}` with antisymmetric `A` is zero. -/
theorem improvement {X : Fin 4 → T.L} (A : Fin 4 → Fin 4 → T.L) (as : ∀ ρ μ, A ρ μ = -A μ ρ)
    (hX : ∀ μ, X μ = ∑ ρ, T.der ρ (A ρ μ)) {F : Test} {l : Word T.L} (s : ∀ μ, SepA (partialT μ F :: tests l)) :
    ∑ μ, ω ((X μ, partialT μ F) :: l) = 0 := by
  have e (μ) : ω ((X μ, partialT μ F) :: l) = ∑ ρ, -ω ((A ρ μ, partialT ρ (partialT μ F)) :: l) := by
    rw [hX, w_sum L _ _ (s μ)]; exact Finset.sum_congr rfl fun ρ _ => w_der L ρ (s μ)
  simp only [e]
  have a : ∑ μ, ∑ ρ, -ω ((A ρ μ, partialT ρ (partialT μ F)) :: l) = -∑ μ, ∑ ρ, -ω ((A ρ μ, partialT ρ (partialT μ F)) :: l) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [as ρ μ, ← neg_one_smul ℂ (A μ ρ), w_smul L _ (sep_partial ρ (s μ)), partial_comm ρ μ]; ring
  linear_combination (1 / 2 : ℂ) * a

/-! ## Two fluxes -/

/-- **The flux of a varied current is the anticommutator of the variations.** -/
theorem nested {J K : Fin 4 → T.L} {δ η : Module.End ℂ T.L} (wJ : Ward T ω J δ) (wK : Ward T ω K η)
    (pJ : ∀ μ, T.par (J μ) = -J μ) (pK : ∀ μ, T.par (K μ) = -K μ)
    (pδ : ∀ V, T.par (δ V) = -δ (T.par V)) (pη : ∀ V, T.par (η V) = -η (T.par V))
    {V : T.L} {e : ℂ} (hV : T.par V = e • V) (he : e = 1 ∨ e = -1) {g F : Test} {l : Word T.L}
    (s : SepA (g :: tests l)) (c : Cut g F) (d : ∀ f ∈ tests l, Disjoint (tsupport F) (tsupport f)) :
    ∑ μ, ω ((η (J μ), partialT μ F) :: (V, g) :: l) = ω ((η (δ V) + δ (η V), g) :: l) := by
  obtain ⟨sg, sd, sl⟩ := sepA_cons.1 s
  obtain ⟨cF, O, hO, sO, one⟩ := id c
  have e2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have he' : -e = 1 ∨ -e = -1 := by rcases he with rfl | rfl <;> simp
  -- the outer and the inner cutoff
  obtain ⟨F₂, c₂, d₂⟩ := cut_away (g := F) (l := tests l) (sepA_cons.2 ⟨cF, d, sl⟩)
  obtain ⟨F₃, c₃, d₃⟩ := cut_in g sg hO sO
  obtain ⟨cF₂, O₂, hO₂, sO₂, one₂⟩ := id c₂
  obtain ⟨cF₃, O₃, hO₃, sO₃, one₃⟩ := id c₃
  have sgF : tsupport g ⊆ tsupport F := fun x hx => subset_tsupport _ (by rw [mem_support, one x (sO hx)]; exact one_ne_zero)
  have c₂g : Cut g F₂ := ⟨cF₂, O₂, hO₂, sgF.trans sO₂, one₂⟩
  have shellO (μ) : Disjoint (tsupport (partialT μ F)) O := partial_away hO one
  have s3F : tsupport F₃ ⊆ tsupport F := fun x hx => subset_tsupport _ (by rw [mem_support, one x (d₃ hx)]; exact one_ne_zero)
  have d₃l : ∀ f ∈ tests l, Disjoint (tsupport F₃) (tsupport f) := fun f hf => (d f hf).mono_left s3F
  -- their difference
  set F₁ := F₂ + (-1 : ℂ) • F₃ with hF₁
  have val (x : E4) : F₁ x = F₂ x - F₃ x := by
    change F₂ x + (-1 : ℂ) * F₃ x = _; ring
  have t₁ : tsupport F₁ ⊆ tsupport F₂ ∪ tsupport F₃ :=
    (tsupport_sum F₂ ((-1 : ℂ) • F₃)).trans (Set.union_subset_union_right _ (closure_mono (support_const_smul_subset _ _)))
  have cF₁ : HasCompactSupport F₁ := (cF₂.isCompact.union cF₃.isCompact).of_isClosed_subset (isClosed_tsupport _) t₁
  have F₁g : Disjoint (tsupport F₁) (tsupport g) := by
    refine Set.disjoint_right.2 fun x hx => not_mem_tsupport_iff_eventuallyEq.2 ?_
    filter_upwards [hO₂.mem_nhds (sO₂ (sgF hx)), hO₃.mem_nhds (sO₃ hx)] with y a b
    rw [val, one₂ y a, one₃ y b, sub_self]; rfl
  have F₁l : ∀ f ∈ tests l, Disjoint (tsupport F₁) (tsupport f) := fun f hf =>
    ((d₂ f hf).union_left (d₃l f hf)).mono_left t₁
  have cut₁ (μ) : Cut (partialT μ F) F₁ := by
    refine ⟨cF₁, O₂ ∩ (tsupport F₃)ᶜ, hO₂.inter (isClosed_tsupport _).isOpen_compl, fun x hx =>
      ⟨sO₂ (partial_support μ F hx), fun h => Set.disjoint_left.1 (shellO μ) hx (d₃ h)⟩, fun x hx => ?_⟩
    rw [val, one₂ x hx.1, image_eq_zero_of_nmem_tsupport hx.2, sub_zero]
  have sF (μ) : SepA (partialT μ F :: g :: tests l) := sep_flux s c d μ
  -- the supports of the double words
  have s₂ (ν μ) : SepA (partialT ν F₂ :: partialT μ F :: g :: tests l) := by
    refine sepA_cons.2 ⟨c₂.compact ν, fun f hf => ?_, sF μ⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (c₂.shell ν).mono_right (partial_support μ F)
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (c₂.shell ν).mono_right sgF
    · exact (d₂ f hf).mono_left (partial_support ν _)
  have s₃ (ν μ) : SepA (partialT ν F₃ :: partialT μ F :: g :: tests l) := by
    refine sepA_cons.2 ⟨c₃.compact ν, fun f hf => ?_, sF μ⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ((shellO μ).symm.mono_left d₃).mono_left (partial_support ν _)
    rcases List.mem_cons.1 hf with rfl | hf
    · exact c₃.shell ν
    · exact (d₃l f hf).mono_left (partial_support ν _)
  have perm {a b : Test} {l : List Test} (h : SepA (a :: b :: l)) : SepA (b :: a :: l) := by
    obtain ⟨a1, a2, a3⟩ := sepA_cons.1 h
    obtain ⟨b1, b2, b3⟩ := sepA_cons.1 a3
    refine sepA_cons.2 ⟨b1, fun f hf => ?_, sepA_cons.2 ⟨a1, fun f hf => a2 f (List.mem_cons_of_mem _ hf), b3⟩⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (a2 b List.mem_cons_self).symm
    · exact b2 f hf
  have cg {a b : Test} {l : List Test} (h : SepA (a :: b :: l)) : SepA (a :: l) := (sepA_cons.1 (perm h)).2.2
  have tl {a : Test} {l : List Test} (h : SepA (a :: l)) : SepA l := (sepA_cons.1 h).2.2
  -- step 1: the flux of `K` around the shell
  have step (μ) : ω ((η (J μ), partialT μ F) :: (V, g) :: l) =
      ∑ ν, ω ((K ν, partialT ν F₂) :: (J μ, partialT μ F) :: (V, g) :: l) -
        ∑ ν, ω ((K ν, partialT ν F₃) :: (J μ, partialT μ F) :: (V, g) :: l) := by
    rw [← wK (J μ) (partialT μ F) F₁ ((V, g) :: l) (sF μ) cF₁ (cut₁ μ).2 (fun f hf => by
      rcases List.mem_cons.1 hf with rfl | hf
      · exact F₁g
      · exact F₁l f hf), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have e := L.rules.test [] ((J μ, partialT μ F) :: (V, g) :: l) (K ν) (-1) (partialT ν F₃) (partialT ν F₂) (s₃ ν μ) (s₂ ν μ)
    simp only [List.nil_append] at e
    rw [hF₁, partial_add, partial_smul, add_comm, e]; ring
  simp only [step, Finset.sum_sub_distrib]
  -- step 2: the outer flux
  have outer : ∑ μ, ∑ ν, ω ((K ν, partialT ν F₂) :: (J μ, partialT μ F) :: (V, g) :: l) = ω ((η (δ V), g) :: l) := by
    rw [Finset.sum_comm, ← wK (δ V) g F₂ l s cF₂ c₂g.2 d₂]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have c1 (μ) : ω ((K ν, partialT ν F₂) :: (J μ, partialT μ F) :: (V, g) :: l) =
        -e * ω ((J μ, partialT μ F) :: (V, g) :: (K ν, partialT ν F₂) :: l) := by
      have h1 : ω ((K ν, partialT ν F₂) :: (J μ, partialT μ F) :: (V, g) :: l) =
          -1 * ω ((J μ, partialT μ F) :: (K ν, partialT ν F₂) :: (V, g) :: l) :=
        pass L [] ((V, g) :: l) (V := J μ) (e := -1) (pK ν) (by rw [pJ, neg_one_smul]) (Or.inr rfl) (s₂ ν μ)
      have h2 : ω ((J μ, partialT μ F) :: (K ν, partialT ν F₂) :: (V, g) :: l) =
          e * ω ((J μ, partialT μ F) :: (V, g) :: (K ν, partialT ν F₂) :: l) :=
        pass L [(J μ, partialT μ F)] l (pK ν) hV he (perm (s₂ ν μ))
      rw [h1, h2]; ring
    have s' : SepA (g :: partialT ν F₂ :: tests l) := perm (sep_flux s c₂g d₂ ν)
    have h3 : ω ((K ν, partialT ν F₂) :: (δ V, g) :: l) = -e * ω ((δ V, g) :: (K ν, partialT ν F₂) :: l) :=
      pass L [] l (V := δ V) (e := -e) (pK ν) (by rw [pδ, hV, map_smul, neg_smul]) he' (sep_flux s c₂g d₂ ν)
    simp only [c1, ← Finset.mul_sum]
    rw [wJ V g F ((K ν, partialT ν F₂) :: l) s' cF ⟨O, hO, sO, one⟩ (fun f hf => by
      rcases List.mem_cons.1 hf with rfl | hf
      · exact (c₂.shell ν).symm
      · exact d f hf), ← h3]
  -- step 3: the inner flux
  have inner : ∑ μ, ∑ ν, ω ((K ν, partialT ν F₃) :: (J μ, partialT μ F) :: (V, g) :: l) = -ω ((δ (η V), g) :: l) := by
    rw [← wJ (η V) g F l s cF ⟨O, hO, sO, one⟩ d, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have s' : SepA (g :: partialT μ F :: tests l) := perm (sF μ)
    have c1 (ν) : ω ((K ν, partialT ν F₃) :: (J μ, partialT μ F) :: (V, g) :: l) =
        e * ω ((K ν, partialT ν F₃) :: (V, g) :: (J μ, partialT μ F) :: l) := by
      have h2 := pass L [(K ν, partialT ν F₃)] l (pJ μ) hV he (s₃ ν μ)
      simpa only [List.singleton_append] using h2
    have h3 : ω ((J μ, partialT μ F) :: (η V, g) :: l) = -e * ω ((η V, g) :: (J μ, partialT μ F) :: l) :=
      pass L [] l (V := η V) (e := -e) (pJ μ) (by rw [pη, hV, map_smul, neg_smul]) he' (sF μ)
    simp only [c1, ← Finset.mul_sum]
    rw [wK V g F₃ ((J μ, partialT μ F) :: l) s' cF₃ c₃.2 (fun f hf => by
      rcases List.mem_cons.1 hf with rfl | hf
      · exact (shellO μ).symm.mono_left d₃
      · exact d₃l f hf), h3]
    ring
  rw [outer, inner, w_add L s]; ring

end

end LatticeDag.WardLabels
