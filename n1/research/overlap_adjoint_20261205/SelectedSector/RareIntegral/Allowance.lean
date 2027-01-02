import RareIntegral.Coarse

/-! Distribute one reserve over all occurrences and all their branches. Only a polynomial in the list sizes enters the positive-order rate. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open WickJets (priced)
open ProtectedIntegral (Form amplitude)
open scoped ContDiff
open Classical
variable {k N : ℕ} {R D A B L : ℝ} {z w : ℂ} {v : Fin k → Fin 3 → ℝ}

def divisor (d k : ℕ) := ((d:ℝ)+1)*(k+2)

theorem divisor_one (d k : ℕ) : 1 ≤ divisor d k :=
  one_le_mul_of_one_le_of_one_le (by simp) (by linarith [(Nat.cast_nonneg (α:=ℝ) k)])

theorem divisor_pos (d k : ℕ) : 0 < divisor d k := zero_lt_one.trans_le (divisor_one _ _)

def allowance (d : ℕ) (m : Form) (ok : Prop) (R : ℝ) (v : Fin k → Fin 3 → ℝ) (b : Choice k) :=
  mass m ok R v b + (divisor d k)⁻¹

variable (d : ℕ) (m : Form) (ok : Prop) (b : Choice k)

theorem allowance_nn : 0 ≤ allowance d m ok R v b :=
  add_nonneg (mass_nn _ _ _ _ _) (inv_nonneg.mpr (divisor_pos _ _).le)

theorem allowance_sum (hr : 0 < R) (v : Fin k → Fin 3 → ℝ) :
    ∑ b, allowance d m ok R v b = 1+((d:ℝ)+1)⁻¹ := by
  unfold allowance
  rw [Finset.sum_add_distrib,mass_total hr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Choice,Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one,divisor]
  have e : (k:ℝ)+1+1 = k+2 := by ring
  rw [e,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (by positivity : (k:ℝ)+2 ≠ 0),one_mul]

theorem paid :
    2*amplitude m z ≤ 2*divisor d k*(amplitude m z*allowance d m ok R v b) := by
  have q : 1 ≤ divisor d k * allowance d m ok R v b := by
    rw [allowance,mul_add,mul_inv_cancel₀ (divisor_pos _ _).ne']
    exact le_add_of_nonneg_left (mul_nonneg (divisor_pos _ _).le (mass_nn _ _ _ _ _))
  rw [show 2*divisor d k*(amplitude m z*allowance d m ok R v b) =
    (2*amplitude m z)*(divisor d k*allowance d m ok R v b) by ring]
  exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (ProtectedIntegral.amplitude_nn _ _)) q

theorem sharpen (hw : ‖w‖ ≤ 1) :
    ‖branch m ok R z w v b‖ ≤ amplitude m z*allowance d m ok R v b :=
  (value m ok b hw).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (inv_nonneg.mpr (divisor_pos _ _).le))
    (ProtectedIntegral.amplitude_nn _ _))

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.divisor
#print axioms XuGap.RareIntegral.divisor_one
#print axioms XuGap.RareIntegral.divisor_pos
#print axioms XuGap.RareIntegral.allowance
#print axioms XuGap.RareIntegral.allowance_nn
#print axioms XuGap.RareIntegral.allowance_sum
#print axioms XuGap.RareIntegral.paid
#print axioms XuGap.RareIntegral.sharpen
