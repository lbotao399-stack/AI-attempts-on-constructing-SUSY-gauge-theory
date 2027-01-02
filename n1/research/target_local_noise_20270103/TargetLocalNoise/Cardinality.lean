import TargetLocalNoise.Budget
import TargetLocalNoise.Suppress

/-! The roster may itself grow with the cutoff. Only its logarithm occurs in the power of the buffer. -/

namespace TargetLocalNoise
noncomputable section
variable {k n r : ℕ} {W m v : ℝ}

def prefactor (n : ℕ) (m v : ℝ) :=
  (2*(3+m+v))^n + (2^n * n.factorial : ℝ)

theorem roster_rate (hw : 1 ≤ W) (he : Real.log (2*(k:ℝ)) ≤ (W^r)^2) :
    rate k ≤ 2*W^r := by
  have h := one_le_pow₀ hw (n:=r)
  unfold rate
  exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩

theorem roster_level (hw : 1 ≤ W) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (he : Real.log (2*(k:ℝ)) ≤ (W^r)^2) :
    level k m v ≤ (3+m+v)*W^r := by
  have h := one_le_pow₀ hw (n:=r)
  unfold level
  linarith [mul_le_mul_of_nonneg_left (roster_rate hw he) (show 0 ≤ v/2+1 by positivity),
    mul_le_mul_of_nonneg_left h (show 0 ≤ 1+m by positivity)]

theorem roster_moment (hw : 1 ≤ W) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (he : Real.log (2*(k:ℝ)) ≤ (W^r)^2) (n : ℕ) :
    costMoment k n m v ≤ prefactor n m v * W^(r*n) := by
  have l := level_nonneg (k:=k) hm hv
  have le := roster_level hw hm hv he
  rw [costMoment,prefactor,add_mul,pow_mul]
  apply add_le_add
  · rw [← mul_pow,mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ hw))

def jointPower (p q r h e : ℕ) := h+6*e+r*(p+6*q)

def jointConstant (p q : ℕ) (m v R D : ℝ) :=
  priceJoint R D * prefactor (p+6*q) m v

theorem roster_joint {R D R₀ D₀ : ℝ} {h e : ℕ}
    (hw : 1 ≤ W) (hm : 0 ≤ m) (hv : 0 ≤ v) (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hu : 0 ≤ R₀) (hk : 0 ≤ D₀) (he : Real.log (2*(k:ℝ)) ≤ (W^r)^2)
    (hs : R ≤ R₀*W^h) (hg : D ≤ D₀*W^e) (p q : ℕ) :
    noiseCost k p q m v R D ≤ jointConstant p q m v R₀ D₀ * W^(jointPower p q r h e) := by
  have hs' : priceJoint R D ≤ priceJoint R₀ D₀ * W^(h+6*e) := by
    simpa only [loss,priceJoint,mul_assoc] using loss_row hu hk hd hr hw hs hg
  have hv' := roster_moment hw hm hv he (p+6*q)
  unfold noiseCost jointConstant jointPower
  rw [pow_add W (h+6*e)]
  have h' := level_nonneg (k:=k) hm hv
  refine (mul_le_mul hs' hv' (by unfold costMoment; positivity)
    (le_trans (by unfold priceJoint; positivity) hs')).trans_eq ?_
  ring

end
end TargetLocalNoise

#print axioms TargetLocalNoise.prefactor
#print axioms TargetLocalNoise.roster_rate
#print axioms TargetLocalNoise.roster_level
#print axioms TargetLocalNoise.roster_moment
#print axioms TargetLocalNoise.jointPower
#print axioms TargetLocalNoise.jointConstant
#print axioms TargetLocalNoise.roster_joint
