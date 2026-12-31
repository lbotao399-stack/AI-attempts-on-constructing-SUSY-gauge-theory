import DerivativeFields.Gluing
import LatticeDag.Split.Fields.Glue1

/-! # A dimension criterion on ordinary profiles -/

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
variable {A : Submodule ℂ Fam} {B : ℕ → Submodule ℂ Fam}
open LatticeDag.Symmetry
variable {a b : Fin 4}
open OneChoice
variable {J : ℕ → Renormalization tr} {q : ℕ → Module.End ℂ Label}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
open Module
variable {d : ℕ → ℕ}

/-! A dimension test on finite families in the original space before any selection. -/

def sample (tr : Trajectory) (A : Submodule ℂ Fam) (k : ℕ)
    (U : Fin k → Fam) : Fin k → Fam ⧸ OneMap.null tr A :=
  fun j => (OneMap.null tr A).mkQ (U j)

/-- Even in an infinite ambient module it suffices to test lists of length d+1. -/
def Upper (tr : Trajectory) (A : Submodule ℂ Fam) (n d : ℕ) : Prop :=
  ∀ U : Fin (d+1) → Fam, (∀ j, U j ∈ A) → (∀ j, OneMap.Good tr n (U j)) →
    ¬ LinearIndependent ℂ (sample tr A (d+1) U)

/-- At each level a possibly different schedule supplies d independent labels. -/
def Lower (R : Renormalization tr) (A : Submodule ℂ Fam) (n d : ℕ) : Prop :=
  ∃ W : Fin d → Label, (∀ j, W j ∈ Label.dim n) ∧
    LinearIndependent ℂ (sample tr A d (fam R ∘ W))

theorem Upper.span {k : ℕ} {U : Fin k → Fam} (h : Upper tr A n k)
    (ha : ∀ j, U j ∈ A) (hg : ∀ j, OneMap.Good tr n (U j))
    (hi : LinearIndependent ℂ (sample tr A k U)) (hF : F ∈ A) (g : OneMap.Good tr n F) :
    (OneMap.null tr A).mkQ F ∈ Submodule.span ℂ (Set.range (sample tr A k U)) := by
  by_contra hm
  apply h (Fin.cons F U)
  · intro j
    cases j using Fin.cases
    · exact hF
    · exact ha _
  · intro j
    cases j using Fin.cases
    · exact g
    · exact hg _
  have e : sample tr A (k+1) (Fin.cons F U) =
      Fin.cons ((OneMap.null tr A).mkQ F) (sample tr A k U) := by
    ext j
    cases j using Fin.cases <;> rfl
  rw [e, linearIndependent_fin_cons]
  exact ⟨hi,hm⟩

theorem good_fam (R : Renormalization tr) (h : V ∈ Label.dim n) :
    OneMap.Good tr n (fam R V) :=
  ⟨fun i N γ => R.ren_dim i N n V h γ, R.ren_bound n V h⟩

/-! Saturation of the admissible profile space gives simultaneous lifts at every cost. -/

def Exhausts (R : Renormalization tr) (A : Submodule ℂ Fam) (n : ℕ) : Prop :=
  ∀ F ∈ A, OneMap.Good tr n F → ∃ W ∈ Label.dim n, fam R W - F ∈ OneMap.null tr A

theorem exhausts_of_count {k : ℕ} (ha : ∀ V ∈ Label.dim n, fam R V ∈ A)
    (up : Upper tr A n k) (lo : Lower R A n k) : Exhausts R A n := by
  obtain ⟨W, hw, hi⟩ := lo
  intro F hF g
  have a := up.span (U := fam R ∘ W) (fun j => ha _ (hw j))
    (fun j => good_fam R (hw j)) hi hF g
  have b : Submodule.span ℂ (Set.range (sample tr A k (fam R ∘ W))) ≤
      (Label.dim n).map ((OneMap.null tr A).mkQ.comp (fam R)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact ⟨W j, hw j, rfl⟩
  obtain ⟨V, hv, he⟩ := b a
  exact ⟨V, hv, (Submodule.Quotient.eq (OneMap.null tr A)).mp he⟩

/-- Neither an alignment hypothesis for consecutive levels nor a derivative
representative is part of this input. The numbers d n can vary with n. -/
structure Saturated (J : ℕ → Renormalization tr) (A : Submodule ℂ Fam)
    (d : ℕ → ℕ) : Prop extends Stable A where
  fields : ∀ n, ∀ V ∈ Label.dim n, fam (J n) V ∈ A
  parity_mod : ∀ n, ∀ V ∈ Label.dim n,
    fam (J n) (lpar V) - fpar (fam (J n) V) ∈ OneMap.null tr A
  axes_mod : ∀ n a, ∀ V ∈ Label.dim n,
    fam (J n) (lrefl a V) - frefl a (fam (J n) V) ∈ OneMap.null tr A
  upper : ∀ n, Upper tr A n (d n)
  lower : ∀ n, Lower (J n) A n (d n)

theorem Saturated.exhausts (h : Saturated J A d) (n : ℕ) : Exhausts (J n) A n :=
  exhausts_of_count (h.fields n) (h.upper n) (h.lower n)

theorem Saturated.levels (h : Saturated J A d) : Levels J A where
  toStable := h.toStable
  fields := h.fields
  parity_mod := h.parity_mod
  axes_mod := h.axes_mod
  older := by
    intro n V hv
    obtain ⟨W, hw, he⟩ := h.exhausts n _ (h.fields (n+1) V (dim_mono n.le_succ hv))
      (good_fam _ hv)
    exact ⟨W, hw, by simpa using neg_mem he⟩
  higher := fun μ n V hv => h.exhausts (n+2) _
    (h.derivatives μ _ (h.fields n V hv)) (vertical_ren μ _ hv)

/-! The exact rank and all admissible profiles are preserved by gluing. -/

def observed (R : Renormalization tr) (A : Submodule ℂ Fam) (n : ℕ) :
    Label.dim n →ₗ[ℂ] Fam ⧸ OneMap.null tr A :=
  ((OneMap.null tr A).mkQ.comp (fam R)).domRestrict (Label.dim n)

theorem seen_iff_observed :
    F ∈ seen R A n ↔ (OneMap.null tr A).mkQ F ∈ LinearMap.range (observed R A n) := by
  constructor
  · intro h
    obtain ⟨_, ⟨W, hw, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp h
    refine ⟨⟨W,hw⟩, ?_⟩
    rw [map_add, show (OneMap.null tr A).mkQ z = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hz, add_zero]
    rfl
  rintro ⟨W,hw⟩
  exact seen_mod ((Submodule.Quotient.eq _).mp hw) (seen_label R A W.property)

theorem Saturated.full (h : Saturated J A d) (c : Coherent J A R) (n : ℕ) :
    Exhausts R A n := by
  intro F hf hg
  obtain ⟨V,hv,he⟩ := h.exhausts n F hf hg
  obtain ⟨W,hw⟩ := seen_iff_observed.mp (seen_mod he (c.includes_levels n V hv))
  exact ⟨W, W.property, (Submodule.Quotient.eq _).mp hw⟩

theorem Saturated.rank (h : Saturated J A d) (c : Coherent J A R) (n : ℕ) :
    finrank ℂ (LinearMap.range (observed R A n)) = d n := by
  obtain ⟨W, hw, hi⟩ := h.lower n
  let U := fam (J n) ∘ W
  have eq : LinearMap.range (observed R A n) =
      Submodule.span ℂ (Set.range (sample tr A (d n) U)) := by
    apply le_antisymm
    · rintro _ ⟨V, rfl⟩
      exact (h.upper n).span (U := U) (fun j => h.fields n _ (hw j))
        (fun j => good_fam _ (hw j)) hi (c.covers.admitted V) (good_fam _ V.property)
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact seen_iff_observed.mp (c.includes_levels n _ (hw j))
  rw [eq, finrank_span_eq_card hi, Fintype.card_fin]

/-! The exact number of fields invisible against the ambient separated words. -/

def invisible (R : Renormalization tr) (A : Submodule ℂ Fam) (n : ℕ) : Submodule ℂ Label :=
  (OneMap.null tr A).comap (fam R) ⊓ Label.dim n

theorem observed_ker (R : Renormalization tr) (A : Submodule ℂ Fam) (n : ℕ) :
    LinearMap.ker (observed R A n) =
      (invisible R A n).comap (Label.dim n).subtype := by
  ext V
  rw [LinearMap.mem_ker, Submodule.mem_comap, invisible, Submodule.mem_inf,
    Submodule.mem_comap, Submodule.coe_subtype, and_iff_left V.property]
  exact Submodule.Quotient.mk_eq_zero _

theorem rank_null (R : Renormalization tr) (A : Submodule ℂ Fam) (n : ℕ) :
    finrank ℂ (LinearMap.range (observed R A n)) + finrank ℂ (invisible R A n) =
      finrank ℂ (Label.dim n) := by
  have e := (observed R A n).finrank_range_add_finrank_ker
  rw [observed_ker, (Submodule.comapSubtypeEquivOfLe
    (show invisible R A n ≤ Label.dim n from inf_le_right)).finrank_eq] at e
  exact e

theorem Saturated.count (h : Saturated J A d) (c : Coherent J A R) (n : ℕ) :
    d n + finrank ℂ (invisible R A n) = finrank ℂ (Label.dim n) := by
  simpa only [h.rank c] using rank_null R A n

/-- The numerical comparison uses just the free polynomials, without any statement
about the null space of a reconstructed theory. -/
def freeSize (n : ℕ) : ℕ :=
  finrank ℂ (Label.dim n) - finrank ℂ ↥(freeNull ⊓ Label.dim n)

theorem free_count (h : Saturated J A freeSize) (c : Coherent J A R) (n : ℕ) :
    finrank ℂ (invisible R A n) = finrank ℂ ↥(freeNull ⊓ Label.dim n) := by
  have e := h.count c n
  have hle : finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n) :=
    Submodule.finrank_mono inf_le_right
  unfold freeSize at e
  omega

/-! The upper count alone bounds the visible rank of any admitted schedule. -/

theorem independent_list (R : Renormalization tr) (A : Submodule ℂ Fam) (n k : ℕ)
    (h : k ≤ finrank ℂ (LinearMap.range (observed R A n))) :
    Lower R A n k := by
  let f := observed R A n
  let b := finBasis ℂ (LinearMap.range f)
  let v := fun j : Fin k => b (Fin.castLE h j)
  have hv : LinearIndependent ℂ v := b.linearIndependent.comp _ (Fin.castLE_injective h)
  choose W hw using fun j => (v j).property
  refine ⟨fun j => W j, fun j => (W j).property, ?_⟩
  have e : sample tr A k (fam R ∘ fun j => (W j : Label)) =
      (LinearMap.range f).subtype ∘ v := funext hw
  rw [e]
  exact hv.map' _ (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))

theorem Upper.bound {k : ℕ} (h : Upper tr A n k) (ha : ∀ V, fam R V ∈ A) :
    finrank ℂ (LinearMap.range (observed R A n)) ≤ k := by
  by_contra! e
  obtain ⟨W, hw, hi⟩ := independent_list R A n (k+1) e
  exact h (fam R ∘ W) (fun j => ha _) (fun j => good_fam _ (hw j)) hi

theorem Upper.invisible {n : ℕ} (h : Upper tr A n (freeSize n)) (ha : ∀ V, fam R V ∈ A) :
    finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (invisible R A n) := by
  have e := rank_null R A n
  have b := h.bound ha
  have hle : finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n) :=
    Submodule.finrank_mono inf_le_right
  unfold freeSize at b
  omega

/-! Field equations for every smooth realization from an upper count on ordinary fields. -/

theorem zero_reading (ha : ∀ V, fam P.R V ∈ A) (hv : fam P.R V ∈ OneMap.null P.tr A)
    (hn : Ordered.Near P.tr (corrA P.R) (corrAO R')) (s : Selection P.R) (p : Probe) :
    Tiny (read R' s p V) := by
  have z := hv.2 p.k _ p.f p.j
    (upd_mem (G := fam P.R ∘ p.V) (fun j => ha _) p.j hv.1) p.sep (by simp)
  simp_rw [corr_label] at z
  apply (((tiny_of_iterLim z).sub s.hp s.hc).add (near_read hn s p V).neg).congr
  intro i N
  ring

theorem invisible_le (ha : ∀ V, fam P.R V ∈ A)
    (hn : Ordered.Near P.tr (corrA P.R) (corrAO R'))
    (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) (n : ℕ) :
    invisible P.R A n ≤ FieldNodes.null (E.G s) ⊓ Label.dim n := by
  intro V hv
  refine ⟨?_, hv.2⟩
  change V ∈ FieldNodes.null (E.G s)
  rw [← table_ker h, LinearMap.mem_ker]
  funext p
  have z := zero_reading ha (V := V) hv.1 hn s p
  have e := tiny_match_iff (row_tiny h hw p V)
    (H := fun _ _ => 0) (b := 0)
    (by simp only [sub_self]; exact LatticeDag.Split.Tiny.zero)
  exact e.mp (by simpa only [sub_zero] using z)

/-- This direction requires neither the lower bound nor the dimension of any limit theory.
It does not use the derivative clause. -/
theorem equations (ha : ∀ V, fam P.R V ∈ A)
    (up : ∀ n, Upper P.tr A n (freeSize n))
    (hn : Ordered.Near P.tr (corrA P.R) (corrAO R'))
    (sm : LatticeDag.Split.SmoothPoints E) (hw : SeparatedWordsO P R' E) :
    FieldEquations P E := by
  intro s n
  exact ((up n).invisible ha).trans
    (Submodule.finrank_mono (invisible_le ha hn (sm s) hw n))

#print axioms DerivativeFields.sample
#print axioms DerivativeFields.Upper
#print axioms DerivativeFields.Lower
#print axioms DerivativeFields.Upper.span
#print axioms DerivativeFields.good_fam
#print axioms DerivativeFields.Exhausts
#print axioms DerivativeFields.exhausts_of_count
#print axioms DerivativeFields.Saturated
#print axioms DerivativeFields.Saturated.exhausts
#print axioms DerivativeFields.Saturated.levels
#print axioms DerivativeFields.observed
#print axioms DerivativeFields.seen_iff_observed
#print axioms DerivativeFields.Saturated.full
#print axioms DerivativeFields.Saturated.rank
#print axioms DerivativeFields.invisible
#print axioms DerivativeFields.observed_ker
#print axioms DerivativeFields.rank_null
#print axioms DerivativeFields.Saturated.count
#print axioms DerivativeFields.freeSize
#print axioms DerivativeFields.free_count
#print axioms DerivativeFields.independent_list
#print axioms DerivativeFields.Upper.bound
#print axioms DerivativeFields.Upper.invisible
#print axioms DerivativeFields.zero_reading
#print axioms DerivativeFields.invisible_le
#print axioms DerivativeFields.equations

end DerivativeFields
end
