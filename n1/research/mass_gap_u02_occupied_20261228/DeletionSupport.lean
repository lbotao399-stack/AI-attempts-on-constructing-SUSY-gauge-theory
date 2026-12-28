import XuGap.WordSupport
import XuGap.EquationDeletions

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Deletion support and the exact saturated endpoint

A nonzero summand must meet its local pairing and every support
test on the *remaining* ordered rows. Cancellation of the full
signed sum is allowed.
-/

variable {I : Type} [Fintype I]

def cutWeight (W : Ket I) (z : Test I) (l : List (Test I)) (i : Fin l.length) :=
  (-1:ℂ)^i.val * (z ⬝ᵥ l.get i) * W (letters (l.eraseIdx i.val))

theorem cut_ne (W : Ket I) (z : Test I) (l : List (Test I)) (i : Fin l.length) :
    cutWeight W z l i ≠ 0 ↔ z ⬝ᵥ l.get i ≠ 0 ∧ W (letters (l.eraseIdx i.val)) ≠ 0 := by
  simp [cutWeight,mul_ne_zero_iff]

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    {W : Ket r.slots} {u z : Test r.slots}

def Eligible (z : Test r.slots) (l : List (Test r.slots)) (i : Fin l.length) :=
  z ⬝ᵥ l.get i ≠ 0 ∧ Surviving r U (l.eraseIdx i.val)

theorem cut_support (s : WordSupport r U W)
    (l : List (Test r.slots)) (i : Fin l.length) (t : cutWeight W z l i ≠ 0) :
    Eligible r U z l i :=
  ⟨((cut_ne _ _ _ _).mp t).1,s _ ((cut_ne _ _ _ _).mp t).2⟩

open scoped Classical in
theorem filtered_cuts (s : WordSupport r U W) (h : Deletes W u z)
    (l : List (Test r.slots)) :
    W (letters (u::l)) = ∑ i ∈ univ.filter (Eligible r U z l), cutWeight W z l i := by
  rw [h.ordered]
  exact (sum_subset (filter_subset _ _) fun i hi t =>
    Classical.byContradiction fun d => t (mem_filter.mpr ⟨hi,cut_support r U s l i d⟩)).symm

theorem cut_required (s : WordSupport r U W) (h : Deletes W u z)
    (l : List (Test r.slots)) (t : W (letters (u::l)) ≠ 0) :
    ∃ i : Fin l.length, Eligible r U z l i := by
  by_contra! d
  apply t
  rw [h.ordered]
  exact sum_eq_zero fun i _ => Classical.byContradiction fun a => d i (cut_support r U s l i a)

theorem centered_cut_iff (ha : gaugeDensity r.beta U ≠ 0)
    (z : Test r.slots) (l : List (Test r.slots)) (i : Fin l.length)
    (t : modeCount r U = (l.eraseIdx i.val).length) :
    cutWeight (centeredSource U) z l i ≠ 0 ↔ Eligible r U z l i := by
  refine ⟨cut_support r U (support_centered r U ha) l i,fun h => ?_⟩
  apply (cut_ne _ _ _ _).mpr
  refine ⟨h.1,?_⟩
  have d := (leading_exact r U ha _ t).mpr h.2.sees
  rwa [← letters_blade,List.ofFn_get] at d

theorem original_cut_iff (ha : gaugeDensity r.beta U ≠ 0)
    (z : Test r.slots) (l : List (Test r.slots)) (i : Fin l.length)
    (t : modeCount r U = (l.eraseIdx i.val).length) :
    cutWeight (original U) z l i ≠ 0 ↔ Eligible r U z l i := by
  refine ⟨cut_support r U (support_original r U ha) l i,fun h => ?_⟩
  apply (cut_ne _ _ _ _).mpr
  refine ⟨h.1,?_⟩
  have d : original U (blade (l.eraseIdx i.val).get) ≠ 0 := by
    rw [original,field_read]
    exact (exact_saturation r U ha _ t).mpr h.2.sees
  rwa [← letters_blade,List.ofFn_get] at d

#print axioms XuGap.OriginalMeasure.Occupied.cut_ne
#print axioms XuGap.OriginalMeasure.Occupied.cut_support
#print axioms XuGap.OriginalMeasure.Occupied.filtered_cuts
#print axioms XuGap.OriginalMeasure.Occupied.cut_required
#print axioms XuGap.OriginalMeasure.Occupied.centered_cut_iff
#print axioms XuGap.OriginalMeasure.Occupied.original_cut_iff

end XuGap.OriginalMeasure.Occupied
