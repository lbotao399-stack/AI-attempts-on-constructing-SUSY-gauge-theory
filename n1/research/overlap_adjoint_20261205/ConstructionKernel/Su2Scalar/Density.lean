import Su2Scalar.Size

/-! The two extensive bounds follow from pair counting. The finite subtraction uses the very same lifted operator, seams, mass and lattice. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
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

variable [NeZero n] {β : ℝ} {U : Config (n*3)} {m : ℝ}

theorem log_bounds (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    -(6*((n*3:ℕ):ℝ)^4) * Real.log 10000 ≤ Real.log (pf (lifted U m)).re ∧
    Real.log (pf (lifted U m)).re ≤ 6*((n*3:ℕ):ℝ)^4 * Real.log (max 1 m + 1) := by
  obtain ⟨hp,hr,hs⟩ := positive e h hm
  have hsq : ‖(lifted U m).det‖ = (pf (lifted U m)).re^2 := by
    rw [← hs,norm_pow]
    exact congrArg (· ^ 2) ((congrArg norm hr).symm.trans (Complex.norm_of_nonneg hp.le))
  have hd : Fintype.card (Slot (n*3)) = 12 * (n*3)^4 := by
    rw [Fintype.card_congr (slotOrder (n*3)),Fintype.card_fin,slotCount_eq]
  have hi := (all_admitted h hm (lifted U m) (by simp)).2.2.1
  have hl := det_bound _ (by norm_num : (0:ℝ) < 10000) hi
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,norm_inv,hsq,hd] at hl
  have hu := det_bound _ (by positivity : (0:ℝ) < max 1 m + 1) (lift_size h hm)
  rw [hsq,hd] at hu
  have h₁ := Real.log_le_log (by positivity) hl
  have h₂ := Real.log_le_log (by positivity) hu
  rw [Real.log_inv,Real.log_pow,Real.log_pow] at h₁
  rw [Real.log_pow,Real.log_pow] at h₂
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith

def vacuumLog (U : Config (n*3)) (m : ℝ) : ℝ :=
  Real.log (pf (lifted U m)).re - Real.log (pf (lifted (1 : Config (n*3)) m)).re

theorem flat_support (n : ℕ) [NeZero n] (β : ℝ) :
    (1 : Config n) ∈ closure {V | gaugeDensity β V ≠ 0} :=
  subset_closure (show gaugeDensity β (1:Config n) ≠ 0 from (ActualU2GaugeMass.identity_gauge_positive β).ne')

theorem flat_subtracted (n : ℕ) [NeZero n] (m : ℝ) :
    vacuumLog (1:Config (n*3)) m = 0 := sub_self _

theorem density_bound (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    |vacuumLog U m| ≤ 6*((n*3:ℕ):ℝ)^4 * (Real.log 10000 + Real.log (max 1 m + 1)) := by
  obtain ⟨h₁,h₂⟩ := log_bounds e h hm
  obtain ⟨h₃,h₄⟩ := log_bounds e (flat_support (n*3) β) hm
  rw [vacuumLog,abs_le]
  constructor <;> linarith

end XuGap.Su2Construction.Scalar
end
