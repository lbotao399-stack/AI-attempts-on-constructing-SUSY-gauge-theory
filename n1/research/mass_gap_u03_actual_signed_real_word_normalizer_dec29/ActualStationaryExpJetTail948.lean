import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Uniform actual Lie-edge exponential third-order remainder.
The real stationary edge logarithm is a genuine matrix path; no
replacement of curved exponential by an independent fitted jet. -/
noncomputable section
namespace XuGap.ActualStationaryExpJetTail948
open scoped BigOperators
open NormedSpace
variable {A:Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

def coeff (x:A) (n:ℕ):A:=((n.factorial:ℝ)⁻¹) • x^n

omit [NormOneClass A] in theorem coeff_summable (x:A):Summable (coeff x):=by
  simpa [coeff] using (norm_expSeries_summable' (𝕂:=ℝ) x).of_norm

omit [NormOneClass A] in theorem exp_split (x:A):
    exp ℝ x = 1+x+(1/2:ℝ) • x^2+∑' k:ℕ,coeff x (k+3) := by
  rw [exp_eq_tsum]
  change ∑' n,coeff x n = _
  have h:Summable (coeff x):=coeff_summable x
  rw [←h.sum_add_tsum_nat_add 3]
  simp [coeff,Finset.sum_range_succ,Nat.factorial,div_eq_mul_inv]

omit [CompleteSpace A] in theorem coeff_norm (x:A) (n:ℕ):‖coeff x n‖≤‖x‖^n := by
  unfold coeff
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hf:((n.factorial:ℝ)⁻¹)≤1:=inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
  calc
    _≤1*‖x^n‖:=mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _≤_:=by simpa using norm_pow_le x n

theorem exp_tail_bound (x:A) (hx:‖x‖≤1/2):
    ‖exp ℝ x - (1+x+(1/2:ℝ) • x^2)‖≤2*‖x‖^3 := by
  rw [exp_split,add_sub_cancel_left]
  have hq:‖x‖<1:=by linarith
  have hs:Summable (fun k:ℕ=>‖x‖^(k+3)):=by
    simpa [pow_add,mul_comm] using (summable_geometric_of_lt_one (norm_nonneg x) hq).mul_left (‖x‖^3)
  have ht:Summable (fun k:ℕ=>‖coeff x (k+3)‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>coeff_norm x (k+3)) hs
  calc
    _≤∑' k,‖coeff x (k+3)‖:=norm_tsum_le_tsum_norm ht
    _≤∑' k,‖x‖^(k+3):=ht.tsum_le_tsum (fun k=>coeff_norm x (k+3)) hs
    _=‖x‖^3*(1-‖x‖)⁻¹:=by
      simp only [pow_add]
      rw [tsum_mul_right,tsum_geometric_of_lt_one (norm_nonneg x) hq,mul_comm]
    _≤2*‖x‖^3:=by
      rw [mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (inv_le_iff_one_le_mul₀ (show 0<1-‖x‖ by linarith)).mpr (by linarith)

end XuGap.ActualStationaryExpJetTail948
end
#print axioms XuGap.ActualStationaryExpJetTail948.exp_split
#print axioms XuGap.ActualStationaryExpJetTail948.coeff_norm
#print axioms XuGap.ActualStationaryExpJetTail948.exp_tail_bound
