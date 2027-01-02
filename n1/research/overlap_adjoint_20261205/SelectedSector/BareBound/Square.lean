import BareBound.Convolution

/-! Use unconditional summability of the finite-dimensional matrix series in its summable case. Its square is the convergent geometric series, without exchanging a conditional sum. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} (H : Op n)
open Finset HasAntidiagonal

def series := ∑' k, terms H k

theorem powers (a : Summable (terms H)) :
    Summable (fun k : ℕ => (slack H)^k) ∧ series H * series H = ∑' k : ℕ, (slack H)^k := by
  have h : Summable (fun k => ‖terms H k‖) := summable_norm_iff.mpr a
  have s := summable_sum_mul_antidiagonal_of_summable_norm' h a h a
  have t := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h h
  simp_rw [diagonal] at s t
  exact ⟨s,t⟩

theorem inverse (a : Summable (terms H)) :
    (1 - slack H)*(series H * series H) = 1 := by
  obtain ⟨s,e⟩ := powers H a
  rw [e]
  exact s.one_sub_mul_tsum_pow

end
end XuGap.BareBound
#print axioms XuGap.BareBound.series
#print axioms XuGap.BareBound.powers
#print axioms XuGap.BareBound.inverse
