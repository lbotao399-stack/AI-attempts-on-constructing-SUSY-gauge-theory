import TargetLocalNoise.Peak

/-! A deterministic level, valid also for one coordinate and zero variance. -/

namespace TargetLocalNoise
noncomputable section
variable {m v : ℝ}
def rate (k : ℕ) : ℝ := Real.sqrt (1+Real.log (2*(k:ℝ)))

def level (k : ℕ) (m v : ℝ) : ℝ := 1 + m + (v/2+1)*rate k

theorem rate_one {k : ℕ} (hk : 0 < k) : 1 ≤ rate k := by
  have h : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have h' := Real.log_nonneg (show 1 ≤ 2*(k:ℝ) from by linarith)
  exact Real.one_le_sqrt.mpr (by linarith)

theorem level_nonneg {k : ℕ} (hm : 0 ≤ m) (hv : 0 ≤ v) : 0 ≤ level k m v := by
  unfold level rate
  positivity

theorem level_cost {k : ℕ} (hk : 0 < k) (m v : ℝ) :
    Real.exp (rate k*(1-level k m v)) *
      ((k:ℝ) * (2*Real.exp (m*rate k + v*(rate k)^2/2))) ≤ 1 := by
  have h : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have l := Real.log_nonneg (show 1 ≤ 2*(k:ℝ) from by linarith)
  have sq : (rate k)^2 = 1+Real.log (2*(k:ℝ)) := Real.sq_sqrt (by linarith)
  rw [show ∀ r : ℝ, (k:ℝ)*(2*r) = Real.exp (Real.log (2*(k:ℝ))) * r from
      fun _ => by rw [Real.exp_log (by positivity)]; ring,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  unfold level
  linarith

end
end TargetLocalNoise

#print axioms TargetLocalNoise.rate
#print axioms TargetLocalNoise.level
#print axioms TargetLocalNoise.rate_one
#print axioms TargetLocalNoise.level_nonneg
#print axioms TargetLocalNoise.level_cost
