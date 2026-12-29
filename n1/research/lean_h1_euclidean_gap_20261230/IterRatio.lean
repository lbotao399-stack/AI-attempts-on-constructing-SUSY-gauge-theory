import LogConvex

/-!
# Successive norm ratios on one orbit
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def iterRatio (T : H →L[ℂ] H) (v : H) (n : ℕ) : ℝ :=
  ‖(T ^ (n+1)) v‖ / ‖(T ^ n) v‖

variable {T : H →L[ℂ] H}

theorem iterRatio_le (T : H →L[ℂ] H) (v : H) (n : ℕ) :
    iterRatio T v n ≤ ‖T‖ := by
  unfold iterRatio
  rw [pow_succ',ContinuousLinearMap.mul_apply]
  by_cases h : (T ^ n) v = 0
  · simp [h]
  exact (div_le_iff₀ (norm_pos_iff.mpr h)).mpr (T.le_opNorm _)

theorem iterRatio_mono (symm : ∀ x y, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ)
    (v : H) (hv : T v ≠ 0) : Monotone (iterRatio T v) := by
  apply monotone_nat_of_le_succ
  intro n
  apply (div_le_div_iff₀ (iter_pos symm v hv n) (iter_pos symm v hv (n+1))).mpr
  rw [← sq,mul_comm _ ‖(T ^ n) v‖]
  exact iter_logConvex symm v n

theorem iterRatio_bound {r : ℝ} (hr : 0 ≤ r) {v : H}
    (he : ∀ n, iterRatio T v n ≤ r) (n : ℕ) :
    ‖(T ^ n) v‖ ≤ r ^ n * ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : (T ^ n) v = 0
    · rw [pow_succ',ContinuousLinearMap.mul_apply,h,map_zero,norm_zero]
      positivity
    have b := (div_le_iff₀ (norm_pos_iff.mpr h)).mp (he n)
    rw [pow_succ' r,mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_left ih hr)

#print axioms XuGap.iterRatio
#print axioms XuGap.iterRatio_le
#print axioms XuGap.iterRatio_mono
#print axioms XuGap.iterRatio_bound
end XuGap
