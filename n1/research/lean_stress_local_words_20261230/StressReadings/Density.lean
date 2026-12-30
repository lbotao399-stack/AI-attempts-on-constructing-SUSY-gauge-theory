import StressReadings.Polarization

/-! Two uses of Hilbert density, avoiding graph convergence for the commutator. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
/-- Density at energy order zero suffices for the word set. -/
def Total (F : Sector T) (A : Set (Combo T)) : Prop :=
  ∀ u : F.U.smooth, ∀ ε > 0, ∃ X ∈ A, ‖((u - vec F X : F.U.smooth) : F.H)‖ < ε

theorem common_words (T : Theory) (hL : LabelSpaces T) :
    ∃ A : Set (Combo T), A.Countable ∧ A ⊆ cpt T ∧
      ∀ F : Sector T, Fields F.theory → Total F A := by
  obtain ⟨A, c, sub, app⟩ := countableWords T hL
  refine ⟨A, c, sub, fun F hf u ε e => ?_⟩
  obtain ⟨X, hx, h⟩ := app F hf u 0 ε e
  rw [GoT.Point.energy_zero] at h
  exact ⟨X,hx,h⟩

theorem total_zero {F : Sector T} {A : Set (Combo T)} (hA : Total F A) (u : F.U.smooth)
    (h : ∀ X ∈ A, ⟪(vec F X : F.H), (u : F.H)⟫_ℂ = 0) : u = 0 := by
  by_contra hn
  have p : 0 < ‖(u : F.H)‖ := norm_pos_iff.mpr (by simpa using hn)
  obtain ⟨X, hx, hd⟩ := hA u _ p
  have b := norm_inner_le_norm (𝕜 := ℂ) ((u - vec F X : F.U.smooth) : F.H) (u : F.H)
  rw [Submodule.coe_sub, inner_sub_left, h X hx, sub_zero, inner_self_eq_norm_sq_to_K] at b
  have b' : ‖(u : F.H)‖ ^ 2 ≤ ‖((u - vec F X : F.U.smooth) : F.H)‖ * ‖(u : F.H)‖ := by
    simpa using b
  exact (not_lt_of_ge b') (by simpa only [pow_two] using mul_lt_mul_of_pos_right hd p)

theorem total_end_zero {F : Sector T} {A : Set (Combo T)} (hA : Total F A)
    (D : Module.End ℂ F.U.smooth) (ha : HasAdj (T := F.theory) D)
    (hz : ∀ X ∈ A, ∀ Y ∈ A, ⟪(vec F X : F.H), (D (vec F Y) : F.H)⟫_ℂ = 0) :
    D = 0 := by
  obtain ⟨B, hB⟩ := ha
  refine LinearMap.ext fun v => total_zero hA _ fun X hx => ?_
  have bz : B (vec F X) = 0 := total_zero hA _ fun Y hy => by
    rw [← inner_conj_symm, ← hB, hz X hx Y hy, map_zero]
  rw [hB, bz]
  simp

theorem zero_of_probes (F : Sector T) (hf : Fields F.theory)
    {A : Set (Combo T)} (hA : Total F A) (n : ℕ) (ν : Fin 4) (V : T.L) (h : Test)
    (hz : ∀ X ∈ A, ∀ Y ∈ A, ∀ j, diagonal F n ν V h (probes X Y j) = 0) :
    defect F.theory n ν V h = 0 :=
  total_end_zero hA _ (defect_adj hf n ν V h)
    fun X hx Y hy => cross_zero F n ν V h X Y (hz X hx Y hy)

#print axioms StressReadings.Total
#print axioms StressReadings.common_words
#print axioms StressReadings.total_zero
#print axioms StressReadings.total_end_zero
#print axioms StressReadings.zero_of_probes

end StressReadings
