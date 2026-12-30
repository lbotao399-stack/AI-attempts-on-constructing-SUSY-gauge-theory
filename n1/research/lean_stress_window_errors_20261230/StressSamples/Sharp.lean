import StressSamples.Tolerance

/-! Two obstructions for identification among holomorphic kernels, including positive constants. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
def constantData (k : ℕ) (z : ℂ) : Data k := fun x => integralRow (fun _ => z) x.val

theorem constantData_apply (k : ℕ) (z : ℂ) (x : ↥(centers k)) (m : ℕ) :
    constantData k z x m = z * (mass x.val m : ℂ) := by
  simp only [constantData, integralRow, smear, product_eq, integral_const_mul,
    integral_complex_ofReal, mass, weight]

theorem constant_distance (k : ℕ) (z w : ℂ) (x : ↥(centers k)) (m : ℕ) :
    dist (constantData k z x m) (constantData k w x m) =
    dist z w * factor ^ k * width m ^ (4*k) := by
  rw [constantData_apply, constantData_apply, dist_eq_norm, ← sub_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (mass_pos _ _).le, mass_scale, ← mul_assoc, dist_eq_norm]

theorem raw_zero (hk : 0 < k) (z : ℂ) (x : ↥(centers k)) :
    Tendsto (constantData k z x) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp (mass_limit x.val hk)).const_mul z
  simp only [Complex.ofReal_zero, mul_zero] at h
  exact h.congr fun m => (constantData_apply k z x m).symm

/-- Both constant kernels are strictly positive. Their common report can be exact for one. -/
theorem order_barrier (k : ℕ) :
    ¬ ∃ d : Data k → ℂ, ∀ z : ℝ, 0 < z → ∀ a : Data k,
      (∀ x m, dist (a x m) (constantData k z x m) ≤ factor ^ k * width m ^ (4*k)) →
      d a = z := by
  rintro ⟨d,h⟩
  have h₁ := h 1 one_pos (constantData k 1) (fun x m => by
    rw [constant_distance]
    simp [mul_nonneg (pow_pos factor_pos k).le (pow_pos (width_pos m) (4*k)).le])
  have h₂ := h 2 (by norm_num) (constantData k 1) (fun x m => by
    rw [constant_distance, dist_eq_norm]
    norm_num)
  have := h₁.symm.trans h₂
  norm_num at this

def alternating (k : ℕ) : Data k :=
  fun x m => if m % 2 = 0 then constantData k 1 x m else constantData k 2 x m

def Half (a b : Data k) : Prop :=
  ∀ x n, a x (2*n) = b x (2*n) ∨ a x (2*n+1) = b x (2*n+1)

theorem half_barrier (k : ℕ) :
    ¬ ∃ d : Data k → ℂ, ∀ z : ℝ, 0 < z → ∀ a : Data k,
      Half a (constantData k z) → d a = z := by
  rintro ⟨d,h⟩
  have h₁ := h 1 one_pos (alternating k) (fun x n => .inl (by simp [alternating]))
  have h₂ := h 2 (by norm_num) (alternating k) (fun x n => .inr (by
    simp only [alternating, if_neg (by omega : (2*n+1)%2 ≠ 0)]
    norm_num))
  have := h₁.symm.trans h₂
  norm_num at this

#print axioms StressSamples.constantData
#print axioms StressSamples.constantData_apply
#print axioms StressSamples.constant_distance
#print axioms StressSamples.raw_zero
#print axioms StressSamples.order_barrier
#print axioms StressSamples.alternating
#print axioms StressSamples.Half
#print axioms StressSamples.half_barrier

end StressSamples
