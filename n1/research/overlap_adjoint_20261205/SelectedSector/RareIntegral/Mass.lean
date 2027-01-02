import RareIntegral.Segment

/-! The value charges form a partition of one on every noise array. Across every first exit, the total value price equals the unsplit price. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open WickJets (priced)
open ProtectedIntegral (Form amplitude)
open scoped ContDiff
open Classical
variable {k N : ℕ} {R D A B L : ℝ} {z w : ℂ} {v : Fin k → Fin 3 → ℝ}

def mass (m : Form) (ok : Prop) (R : ℝ) (v : Fin k → Fin 3 → ℝ) (b : Choice k) :=
  if ok ∧ m = .exponent then
    match b with
    | none => 0
    | some none => interior R v
    | some (some i) => (1-interior R v)*piece R v i
  else
    match b with
    | none => 1
    | some _ => 0

theorem mass_nn (m : Form) (ok : Prop) (R : ℝ) (v : Fin k → Fin 3 → ℝ) (b : Choice k) :
    0 ≤ mass m ok R v b := by
  rcases b with _|(_|i) <;> simp only [mass] <;> split
  · exact le_rfl
  · exact zero_le_one
  · exact (interior_range _ _).1
  · exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr (interior_range _ _).2) (piece_nn _ _ _)
  · exact le_rfl

theorem mass_total (hr : 0 < R) (m : Form) (ok : Prop) (v : Fin k → Fin 3 → ℝ) :
    ∑ b, mass m ok R v b = 1 := by
  rw [Fintype.sum_option,Fintype.sum_option]
  by_cases h : ok ∧ m = .exponent
  · have e := Guarded.small_plateau (fun i => rare R (v i)) (fun i => inner R (v i))
      (fun i ne => (reserve hr (subset_tsupport _ ne)).self_of_nhds)
    simp only [mass,if_pos h,← Finset.mul_sum,piece,Guarded.telescope,interior]
    linear_combination -e
  simp [mass,h]

theorem unit_raw (m : Form) (z : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖ProtectedIntegral.apply m z w‖ ≤ amplitude m z := by
  cases m with
  | direct =>
    rw [ProtectedIntegral.apply,norm_mul,amplitude]
    exact mul_le_of_le_one_right (norm_nonneg _) hw
  | exponent =>
    have e : ‖-z*w‖ ≤ ‖z‖ := by
      rw [norm_mul,norm_neg]
      exact mul_le_of_le_one_right (norm_nonneg _) hw
    exact (KernelJets.exp_error _).trans (mul_le_mul e (Real.exp_le_exp.mpr e)
      (Real.exp_nonneg _) (norm_nonneg _))

theorem value (m : Form) (ok : Prop) (b : Choice k) (hw : ‖w‖ ≤ 1) :
    ‖branch m ok R z w v b‖ ≤ amplitude m z * mass m ok R v b := by
  by_cases h : ok ∧ m = .exponent
  · rcases b with _|(_|i) <;> simp only [branch,mass,if_pos h] <;> rw [h.2]
    · simp
    · exact (split_bound hw).1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (piece_nn _ _ _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (split_bound hw).2 (piece_nn _ _ _)
  cases b <;> simp [branch,mass,h,unit_raw m z hw]

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.mass
#print axioms XuGap.RareIntegral.mass_nn
#print axioms XuGap.RareIntegral.mass_total
#print axioms XuGap.RareIntegral.unit_raw
#print axioms XuGap.RareIntegral.value
