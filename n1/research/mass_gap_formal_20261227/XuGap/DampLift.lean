import XuGap.DampTail
import XuGap.RowAssembly

/-!
# Uniform reconstruction of a polynomial family of compressions

After increasing the order by two, successive weighted cuts differ
by an absolutely summable series in operator norm.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}
variable {S} {K : ℝ} {D : ℝ → H →L[ℂ] H}
    (h : CoherentSlice S physicalUnit D) (u : SliceGrowth D m K)

def JointSpectrum.dampedCut (S : JointSpectrum H) (m : ℕ)
    (D : ℝ → H →L[ℂ] H) (n : ℕ) :=
  S.lower m (D (1 + (n:ℝ)))

def dampBill (K : ℝ) (m n : ℕ) := (2*K*2^m)*(1 / (1+(n:ℝ))^2)

theorem dampBill_sum (K : ℝ) (m : ℕ) : Summable (dampBill K m) :=
  square_weight_sum.mul_left _

include h u in
theorem SliceGrowth.step_cost (n : ℕ) :
    dist (S.dampedCut (m+2) D n) (S.dampedCut (m+2) D (n+1)) ≤ dampBill K m n := by
  have e := h (show 0 < 1+(n:ℝ) by positivity)
    (show 1+(n:ℝ) ≤ 1+((n+1:ℕ):ℝ) by simp)
  simp only [physicalUnit,mul_one] at e
  rw [dist_comm,dist_eq_norm,JointSpectrum.dampedCut,JointSpectrum.dampedCut,← e]
  refine (S.lower_error _ _ (by positivity : 0 ≤ 1+(n:ℝ))).trans ?_
  have d : ‖D (1+((n+1:ℕ):ℝ))‖ ≤ K * (2*(1+(n:ℝ)))^m :=
    (u.poly _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _) u.nonneg)
  have hk := u.nonneg
  calc
    _ ≤ 2 * (K * (2*(1+(n:ℝ)))^m) / (1+(n:ℝ))^(m+2) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left d (by norm_num))
        (by positivity)).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) _)
    _ = dampBill K m n := by
      rw [mul_pow,pow_add,dampBill]
      have hn : 0 < 1+(n:ℝ) := by positivity
      field_simp
      ring

include h u in
theorem SliceGrowth.damped_cost (n : ℕ) :
    ‖S.dampedCut (m+2) D n‖ ≤ K + ∑' i, dampBill K m i := by
  let f := S.dampedCut (m+2) D
  have hz : ‖f 0‖ ≤ K := (S.lower_cost _ _).trans (by simpa using u.poly 0)
  have hd : dist (f 0) (f n) ≤ ∑' i, dampBill K m i :=
    (dist_le_range_sum_of_dist_le n (fun {i} _ => u.step_cost h i)).trans
      ((dampBill_sum K m).sum_le_tsum _ (fun i _ => dist_nonneg.trans (u.step_cost h i)))
  have hb := dist_triangle (f n) (f 0) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (f n)] at hb
  exact hb.trans ((add_le_add hd hz).trans_eq (add_comm _ _))

include h u in
theorem SliceGrowth.damped_exists [CompleteSpace H] :
    ∃ A, Tendsto (S.dampedCut (m+2) D) atTop (𝓝 A) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ (u.step_cost h) (dampBill_sum K m))

#print axioms XuGap.dampBill_sum
#print axioms XuGap.SliceGrowth.step_cost
#print axioms XuGap.SliceGrowth.damped_cost
#print axioms XuGap.SliceGrowth.damped_exists

end XuGap
