import Su2Fine.Comparison
import Su2Fine.Coercivity

/-! Cell Poincaré estimate in the actual link background. The internal comparison errors are summed in quadrature. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open SeaRoots
variable [NeZero n] {β : ℝ} {U : Config (n*3)}

theorem compared_length (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (v : Test (Slot (n*3))) (μ : Fin 4) :
    len ((frame (transport U) - compareShift U μ) *ᵥ v) ≤
      len ((1-shift U μ) *ᵥ v) + error μ * len v := by
  let F := frame (transport U)
  let A := F * shift U μ - compareShift U μ
  have he : F - compareShift U μ = F * (1 - shift U μ) + A := by
    rw [mul_sub,mul_one]
    dsimp only [A]
    abel
  rw [he,Matrix.add_mulVec,← Matrix.mulVec_mulVec]
  apply (column_triangle _ _).trans
  rw [column_length F (cancel_left _)]
  exact add_le_add le_rfl ((column_bound A v).trans
    (mul_le_mul_of_nonneg_right (compare_norm U μ h) (len_nonneg _)))

theorem internal_bound (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (v : Test (Slot (n*3))) (μ : Fin 4) :
    internal (frame (transport U) *ᵥ v) μ ≤
      6/5 * len ((1-shift U μ) *ᵥ v)^2 + 6 * error μ ^ 2 * len v^2 := by
  apply (internal_le _ _ _).trans
  apply (pow_le_pow_left₀ (len_nonneg _) (compared_length h v μ) 2).trans
  linarith only [sq_nonneg (len ((1-shift U μ) *ᵥ v) - 5 * error μ * len v)]

theorem cell_bound (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (v : Test (Slot (n*3))) :
    len v^2 ≤ len (average U *ᵥ v)^2 + 6/5 * gradient U v + 3/32 * len v^2 := by
  have hc := all_cells (frame (transport U) *ᵥ v)
  rw [column_length _ (cancel_left _),Matrix.mulVec_mulVec] at hc
  rw [average,add_assoc]
  apply hc.trans
  apply add_le_add le_rfl
  apply (Finset.sum_le_sum (fun μ _ => internal_bound h v μ)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [error_square]) (sq_nonneg _))

theorem all_admitted (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) {m : ℝ} (hm : 0 ≤ m) :
    ∀ A ∈ ({lifted U m, charge * lifted U m} : Set (Op (n*3))),
      IsUnit A ∧ IsUnit (star A) ∧ ‖A⁻¹‖ ≤ 10000 ∧ ‖(star A)⁻¹‖ ≤ 10000 :=
  both_inverses h hm (cell_bound h)

end XuGap.Su2Construction.Fine
end
