import DerivativeFields.Separated

/-! # Differentiation on the original lattice profiles -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}
open XuGap.ActualFiniteSU2OverlapU01
variable {F : Fam} {i N : ℕ} {γ : List (Fin 4)}

/-! The exact finite-lattice profile for one derivative. -/

/-- Convert a continuum direction to the lattice convention. The new index acts
first on the test, so it is appended to the right. -/
def snoc (μ : Fin 4) : List (Fin 4) ↪ List (Fin 4) :=
  ⟨fun γ => γ ++ [μ - 1], List.append_left_injective _⟩

theorem profile_snoc (μ : Fin 4) (γ : List (Fin 4)) (f : Test) :
    profile (snoc μ γ) f = profile γ (dt μ f) := by
  change profile (γ ++ [μ - 1]) f = _
  simp only [profile, List.foldr_append, List.foldr_cons, List.foldr_nil, sub_add_cancel]
  rfl

def shift (μ : Fin 4) : Module.End ℂ Fam where
  toFun F i N := (F i N).embDomain (snoc μ)
  map_add' F G := by
    funext i N
    exact Finsupp.embDomain_add _ _ _
  map_smul' c F := by
    funext i N
    ext1 γ
    change ((c • F i N).embDomain (snoc μ)) γ = c • ((F i N).embDomain (snoc μ)) γ
    by_cases h : γ ∈ Set.range (snoc μ)
    · obtain ⟨l, rfl⟩ := h
      rw [Finsupp.embDomain_apply, Finsupp.embDomain_apply, Finsupp.smul_apply]
    rw [Finsupp.embDomain_notin_range _ _ _ h, Finsupp.embDomain_notin_range _ _ _ h,
      smul_zero]

theorem shift_snoc (μ : Fin 4) (F : Fam) (i N : ℕ) (γ : List (Fin 4)) :
    shift μ F i N (snoc μ γ) = F i N γ :=
  Finsupp.embDomain_apply _ _ _

theorem shift_miss (F : Fam) (i N : ℕ) (h : γ ∉ Set.range (snoc μ)) :
    shift μ F i N γ = 0 := Finsupp.embDomain_notin_range _ _ _ h

/-! The profile shift preserves the coefficient exponent at the new dimension. -/

theorem snoc_length (μ : Fin 4) (γ : List (Fin 4)) :
    (snoc μ γ).length = γ.length + 1 := by simp [snoc]

theorem shift_good (μ : Fin 4) (h : OneMap.Good tr n F) :
    OneMap.Good tr (n + 2) (shift μ F) := by
  constructor
  · intro i N γ
    by_cases e : γ ∈ Set.range (snoc μ)
    · obtain ⟨l, rfl⟩ := e
      rw [shift_snoc, snoc_length, show n + 2 - 2 * (l.length + 1) = n - 2 * l.length by omega]
      exact h.1 i N l
    rw [shift_miss F i N e]
    exact zero_mem _
  intro γ l ε he
  by_cases e : γ ∈ Set.range (snoc μ)
  · obtain ⟨a, rfl⟩ := e
    obtain ⟨C, hc⟩ := h.2 a l ε he
    refine ⟨C, fun i N => ?_⟩
    rw [shift_snoc, snoc_length, Nat.cast_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      show (n : ℝ) + 2 - 2 * ((a.length : ℝ) + 1) = (n : ℝ) - 2 * a.length by ring]
    exact hc i N
  refine ⟨0, fun i N => ?_⟩
  simp [shift_miss F i N e, coeff]

/-- The subtraction sign belongs to the distributional derivative. -/
def vertical (μ : Fin 4) : Module.End ℂ Fam := (-1 : ℂ) • shift μ

theorem vertical_good (μ : Fin 4) (h : OneMap.Good tr n F) :
    OneMap.Good tr (n + 2) (vertical μ F) :=
  OneMap.Good.smul (-1) (shift_good μ h)

theorem vertical_ren (μ : Fin 4) (R : Renormalization tr) {n : ℕ} {V : Label}
    (h : V ∈ Label.dim n) : OneMap.Good tr (n+2) (vertical μ (fam R V)) :=
  vertical_good μ ⟨fun i N γ => R.ren_dim i N n V h γ, R.ren_bound n V h⟩

/-! The profile shift acts on the original fields, with their own means. -/

theorem shift_smear (tr : Trajectory) (μ : Fin 4) (i N : ℕ) (F : Fam) (f : Test) :
    OneMap.smear tr i N (shift μ F) f = OneMap.smear tr i N F (dt μ f) := by
  funext U
  have e : shift μ F i N = (F i N).embDomain (snoc μ) := rfl
  simp only [OneMap.smear, e, Finsupp.sum_embDomain, profile_snoc]

theorem shift_field (tr : Trajectory) (μ : Fin 4) (i N : ℕ) (F : Fam) (f : Test) :
    OneMap.field tr i N (shift μ F) f = OneMap.field tr i N F (dt μ f) := by
  rw [OneMap.field_eq, OneMap.field_eq, shift_smear]

theorem vertical_field (tr : Trajectory) (μ : Fin 4) (i N : ℕ) (F : Fam) (f : Test) :
    OneMap.field tr i N (vertical μ F) f = -OneMap.field tr i N F (dt μ f) := by
  change OneMap.field tr i N ((-1 : ℂ) • shift μ F) f = _
  rw [OneMap.field_smul, shift_field, neg_one_smul]

theorem shift_corr (tr : Trajectory) (μ : Fin 4) (i N : ℕ) (A : Fin k → Fam) (f : Fin k → Test)
    (j : Fin k) (F : Fam) :
    OneMap.corr tr i N (update A j (shift μ F)) f =
      OneMap.corr tr i N (update A j F) (testD μ j f) := by
  rw [OneMap.corr_eq, OneMap.corr_eq]
  congr 1
  funext l
  by_cases e : l = j
  · subst l
    simp only [testD, update_self, shift_field]
  simp only [testD, update_of_ne e]

/-- No limit or separation, even with other fields next to the insertion. -/
theorem vertical_corr (tr : Trajectory) (μ : Fin 4) (i N : ℕ) (A : Fin k → Fam) (f : Fin k → Test)
    (j : Fin k) (F : Fam) :
    OneMap.corr tr i N (update A j (vertical μ F)) f =
      -OneMap.corr tr i N (update A j F) (testD μ j f) := by
  change OneMap.corr tr i N (update A j ((-1 : ℂ) • shift μ F)) f = _
  rw [OneMap.corr_smul, shift_corr, neg_one_mul]

section
variable {A : Submodule ℂ Fam} {B : ℕ → Submodule ℂ Fam}

/-! The exact profile operation passes to the separated null quotient. -/

theorem vertical_null (h : F ∈ OneMap.null tr A) (ha : vertical μ F ∈ A) :
    vertical μ F ∈ OneMap.null tr A := by
  refine ⟨ha, fun k G f j hg hf he => ?_⟩
  have l := (h.2 k (update G j F) (testD μ j f) j (upd_mem hg j h.1)
    (sep_testD hf μ j) (by simp)).mul_left (-1)
  simp only [neg_one_mul, ← vertical_corr, ← he, update_eq_self, mul_zero] at l
  exact l

theorem corr_label (R : Renormalization tr) (i N : ℕ) (V : Fin k → Label) (f : Fin k → Test)
    (j : Fin k) (W : Label) :
    OneMap.corr tr i N (update (fam R ∘ V) j (fam R W)) f = R.corr i N (update V j W) f := by
  rw [← corr_fam]
  congr 1
  funext l
  by_cases e : l = j
  · subst l
    simp
  simp [e]

theorem corr_residual (R : Renormalization tr) (μ : Fin 4) (i N : ℕ)
    (U : Fin k → Label) (f : Fin k → Test) (j : Fin k) (V W : Label) :
    OneMap.corr tr i N (update (fam R ∘ U) j (fam R W - vertical μ (fam R V))) f =
      R.corr i N (update U j W) f + R.corr i N (update U j V) (testD μ j f) := by
  simp only [sub_eq_add_neg, ← neg_one_smul ℂ (vertical μ _), OneMap.corr_add,
    OneMap.corr_smul, vertical_corr, corr_label, neg_one_mul, neg_neg]

/-! A derivative profile modulo actual null fields suffices on the ordered side. -/

/-- The test concerns the ordinary field immediately before insertion of order and contacts. -/
def Tied (R : Renormalization tr) (A : Submodule ℂ Fam) (μ : Fin 4)
    (D : Module.End ℂ Label) : Prop :=
  ∀ V, fam R (D V) - vertical μ (fam R V) ∈ OneMap.null tr A

theorem tied_limit (hA : ∀ V, fam R V ∈ A) (h : Tied R A μ D) (p : Probe) (V : Label) :
    IterLim (fun i N => R.corr i N (update p.V p.j (D V)) p.f +
      R.corr i N (update p.V p.j V) (testD μ p.j p.f)) 0 := by
  have a := (h V).2 p.k _ p.f p.j
    (upd_mem (G := fam R ∘ p.V) (fun l => hA _) p.j (h V).1) p.sep (by simp)
  simp_rw [corr_residual] at a
  exact a

theorem near_read (h : Ordered.Near P.tr (corrA P.R) (corrAO R')) (s : Selection P.R)
    (p : Probe) (V : Label) :
    Tiny fun i N => P.R.corr (s.p i) (s.c N) (update p.V p.j V) p.f - read R' s p V i N := by
  apply (h.tiny s ((sepA_tests fun j => (update p.V p.j V j, p.f j)).2 p.sep)).congr
  intro i N
  rw [corrA_ofFn]
  rfl

theorem tied_insertion (hA : ∀ V, fam P.R V ∈ A) (h : Tied P.R A μ D)
    (hn : Ordered.Near P.tr (corrA P.R) (corrAO R')) (s : Selection P.R) :
    Insertion R' s μ D := by
  intro V p
  have a := (tiny_of_iterLim (tied_limit hA h p V)).sub s.hp s.hc
  have b := (near_read hn s p (D V)).add (near_read hn s (p.diff μ) V)
  apply (a.add b.neg).congr
  intro i N
  simp only [want, Probe.diff]
  ring

/-! Derivative closure from filtered spanning modulo the original null fields. -/

/-- Only the family algebra enters here. No use of a short-distance limit or a rank formula. -/
structure Tower (R : Renormalization tr) (A : Submodule ℂ Fam) (B : ℕ → Submodule ℂ Fam) : Prop where
  inside : ∀ n, B n ≤ A
  lower : ∀ n, ∀ V ∈ Label.dim n, fam R V ∈ B n
  stable : ∀ μ n, ∀ F ∈ B n, vertical μ F ∈ B (n+2)
  covers : ∀ n, B n ≤ (Label.dim n).map (fam R) ⊔ OneMap.null tr A

theorem Tower.admitted (h : Tower R A B) (V : Label) : fam R V ∈ A := by
  obtain ⟨n, hn⟩ := exists_dim V
  exact h.inside n (h.lower n V hn)

theorem Tower.lift (h : Tower R A B) (μ : Fin 4) :
    ∃ D, Raises D ∧ Tied R A μ D := by
  let Z := OneMap.null tr A
  let L := Z.mkQ.comp (fam R)
  let C := Z.mkQ.comp ((vertical μ).comp (fam R))
  have H : ∀ n, ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim (n + 2), L W = C V := by
    intro n V hV
    obtain ⟨x, ⟨W, hW, rfl⟩, z, hz, he⟩ :=
      Submodule.mem_sup.mp (h.covers _ (h.stable μ n _ (h.lower n V hV)))
    refine ⟨W, hW, ?_⟩
    change Z.mkQ (fam R W) = Z.mkQ (vertical μ (fam R V))
    rw [← he, map_add, show Z.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero Z).mpr hz, add_zero]
  obtain ⟨D, hd, he⟩ := filtered_lift H
  refine ⟨D, hd, fun V => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero Z).mp
  change Z.mkQ (_ - _) = 0
  rw [map_sub, sub_eq_zero]
  exact he V

theorem Tower.uniform (h : Tower P.R A B) (hn : Ordered.Near P.tr (corrA P.R) (corrAO R'))
    (μ : Fin 4) : ∃ D, Raises D ∧ ∀ s, Insertion R' s μ D := by
  obtain ⟨D, hd, ht⟩ := h.lift μ
  exact ⟨D, hd, tied_insertion h.admitted ht hn⟩

end

#print axioms DerivativeFields.snoc
#print axioms DerivativeFields.profile_snoc
#print axioms DerivativeFields.shift
#print axioms DerivativeFields.shift_snoc
#print axioms DerivativeFields.shift_miss
#print axioms DerivativeFields.snoc_length
#print axioms DerivativeFields.shift_good
#print axioms DerivativeFields.vertical
#print axioms DerivativeFields.vertical_good
#print axioms DerivativeFields.vertical_ren
#print axioms DerivativeFields.shift_smear
#print axioms DerivativeFields.shift_field
#print axioms DerivativeFields.vertical_field
#print axioms DerivativeFields.shift_corr
#print axioms DerivativeFields.vertical_corr
#print axioms DerivativeFields.vertical_null
#print axioms DerivativeFields.corr_label
#print axioms DerivativeFields.corr_residual
#print axioms DerivativeFields.Tied
#print axioms DerivativeFields.tied_limit
#print axioms DerivativeFields.near_read
#print axioms DerivativeFields.tied_insertion
#print axioms DerivativeFields.Tower
#print axioms DerivativeFields.Tower.admitted
#print axioms DerivativeFields.Tower.lift
#print axioms DerivativeFields.Tower.uniform

end DerivativeFields
end
