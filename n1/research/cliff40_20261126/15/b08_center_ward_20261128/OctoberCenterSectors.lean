-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson

abbrev SpatialWinding := Bool × Bool × Bool

def spatialCharacter (r h : SpatialWinding) : ℤ :=
  (if r.1 && h.1 then -1 else 1) * (if r.2.1 && h.2.1 then -1 else 1) *
    (if r.2.2 && h.2.2 then -1 else 1)

/-- The full character sum imposes equality of the two boundary windings. -/
theorem spatial_winding_orthogonality : ∀ h k : SpatialWinding,
    (∑ r : SpatialWinding, spatialCharacter r h * spatialCharacter r k) =
      if h = k then 8 else 0 := by decide +kernel

/-- Fourier projection on the spatial twist is valid pointwise at every
October output for a common kernel and integrable fine twisted densities. -/
theorem center_sector_push {c f : Side} {G : Gauge} (S : StepData c f)
    (β : ℝ) (hk : S.IsKernel β G) (F : SpatialWinding → Config G f → ℝ)
    (hf : ∀ h, Integrable (F h) (prior G f)) (r : SpatialWinding) (V : Config G c) :
    S.push β (fun U => (1/8:ℝ) * ∑ h, (spatialCharacter r h : ℝ) * F h U) V =
      (1/8:ℝ) * ∑ h, (spatialCharacter r h : ℝ) * S.push β (F h) V := by
  unfold StepData.push
  simp only [smul_eq_mul]
  calc
    _ = ∫ U, (1/8:ℝ) * ∑ h, (spatialCharacter r h : ℝ) *
          (S.density β U V * F h U) ∂prior G f := by
      apply integral_congr_ae
      filter_upwards with U
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum]
      · simp only [integral_const_mul]
      · intro h _
        exact (S.push_slice hk V (F h) (hf h)).const_mul _

/-- Entrywise contraction on each of n temporal layers bounds its trace
expanded as a sum over closed paths, including signed character entries. -/
theorem center_path_contraction {ι : Type*} (s : Finset ι) (n : ℕ)
    (A B : ι → Fin n → ℝ) (q : ℝ)
    (h : ∀ i ∈ s, ∀ t, ‖A i t‖ ≤ q * B i t) :
    ‖∑ i ∈ s, ∏ t, A i t‖ ≤ q^n * ∑ i ∈ s, ∏ t, B i t := by
  calc
    _ ≤ ∑ i ∈ s, ‖∏ t, A i t‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ∏ t, (q * B i t) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_prod]
      exact Finset.prod_le_prod (fun t _ => norm_nonneg _) (fun t _ => h i hi t)
    _ = _ := by simp [Finset.prod_mul_distrib, Finset.mul_sum]

#print axioms center_path_contraction
#print axioms spatial_winding_orthogonality
#print axioms center_sector_push
end OctoberRecovery
