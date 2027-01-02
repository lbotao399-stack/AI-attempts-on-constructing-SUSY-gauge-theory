import ExactContacts.LayerPrice

/-!
# A continuous truncation of the logarithmic loss at an arbitrary reference value
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

def severity (d : ℕ) := ((4*d+1:ℕ) : ℝ)⁻¹

def shortfall (r h : ℝ) (z : ℂ) := Real.log (max 1 (r / max h ‖z‖))

def inverseTest (d : ℕ) (r h : ℝ) (z : ℂ) := Real.exp (severity d * shortfall r h z)

variable {r h C : ℝ}

theorem severity_pos (d : ℕ) : 0 < severity d := by unfold severity; positivity

theorem severity_le (d : ℕ) : severity d ≤ 1 := by
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ 4*d+1 by omega))

theorem shortfall_nonneg (r h : ℝ) (z : ℂ) : 0 ≤ shortfall r h z :=
  Real.log_nonneg (le_max_left _ _)

theorem shortfall_cont (r : ℝ) (t : 0 < h) : Continuous (shortfall r h) :=
  (continuous_const.max (continuous_const.div (continuous_const.max continuous_norm)
    (fun z => (t.trans_le (le_max_left h ‖z‖)).ne'))).log
      (fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')

theorem inverse_one (d : ℕ) (r h : ℝ) (z : ℂ) : 1 ≤ inverseTest d r h z :=
  Real.one_le_exp (mul_nonneg (severity_pos _).le (shortfall_nonneg _ _ _))

theorem inverse_at (d : ℕ) (t : 0 < h) {z : ℂ} (s : r ≤ ‖z‖) : inverseTest d r h z = 1 := by
  have e : r/max h ‖z‖ ≤ 1 :=
    (div_le_one (t.trans_le (le_max_left _ _))).mpr (s.trans (le_max_right _ _))
  rw [inverseTest,shortfall,max_eq_left e,Real.log_one,mul_zero,Real.exp_zero]

theorem inverse_bound (d : ℕ) (p : 0 ≤ r) (t : 0 < h) (z : ℂ) :
    inverseTest d r h z ≤ max 1 (r/h) := by
  have b : max 1 (r / max h ‖z‖) ≤ max 1 (r/h) :=
    max_le_max le_rfl (div_le_div_of_nonneg_left p t (le_max_left _ _))
  refine le_trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left (shortfall_nonneg _ _ _)
    (severity_le d))) ?_
  rw [shortfall,Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
  exact b

end ExactContacts.Fluctuation
