import TargetLocalNoise.Cardinality

/-! Joint weight including cardinality and buffer growth, in the scale and order of limits of the marked step. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {x y u : ℝ}
def remainder (p q d : ℕ) (m v R D y : ℝ) (n : ℕ) :=
  jointConstant p q m v R D * (2*3^n / (Real.log y)^d)

theorem late {k p q r h e d : ℕ} {R D R₀ D₀ m v a : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ Real.log y)
    (hu : 24 ≤ Real.log (Real.log y))
    (hn : 2*(jointPower p q r h e:ℝ)+d ≤ Real.log (Real.log y))
    (hm : 0 ≤ m) (hv : 0 ≤ v) (hr : 0 ≤ R) (hd : 0 ≤ D) (ha : a ≤ errorAt y)
    (hu' : 0 ≤ R₀) (hk : 0 ≤ D₀) (he : Real.log (2*(k:ℝ)) ≤ ((1+(buffer x:ℝ))^r)^2)
    (hs : R ≤ R₀*(1+(buffer x:ℝ))^h) (hg : D ≤ D₀*(1+(buffer x:ℝ))^e) :
    a * noiseCost k p q m v R D ≤ remainder p q d m v R₀ D₀ y (jointPower p q r h e) := by
  have hw : 1 ≤ 1+(buffer x:ℝ) := le_add_of_nonneg_right (by positivity)
  have hu₁ := roster_joint hw hm hv hr hd hu' hk he hs hg p q
  have nn : 0 ≤ noiseCost k p q m v R D := by
    have lev := level_nonneg (k:=k) hm hv
    unfold noiseCost priceJoint costMoment
    positivity
  refine (mul_le_mul ha hu₁ nn (error_bound (by linarith) hy hu).1).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (suppress hx hxy hy hu _ _ hn)
    (by unfold jointConstant prefactor priceJoint; positivity)

theorem delay {x : ℝ} (hx : 1 ≤ x) (n d : ℕ) :
    ∀ᶠ y : ℝ in atTop, x ≤ y ∧ 1 ≤ Real.log y ∧
      errorAt y * (1+(buffer x:ℝ))^n ≤ 2*3^n / (Real.log y)^d := by
  have h := Real.tendsto_log_atTop
  have k := h.comp h
  filter_upwards [eventually_ge_atTop x, h.eventually (eventually_ge_atTop 1),
    k.eventually (eventually_ge_atTop 24),
    k.eventually (eventually_ge_atTop (2*(n:ℝ)+d))] with y hxy hy hu hb
  exact ⟨hxy,hy,suppress hx hxy hy hu n d hb⟩

end
end TargetLocalNoise

#print axioms TargetLocalNoise.remainder
#print axioms TargetLocalNoise.late
#print axioms TargetLocalNoise.delay
