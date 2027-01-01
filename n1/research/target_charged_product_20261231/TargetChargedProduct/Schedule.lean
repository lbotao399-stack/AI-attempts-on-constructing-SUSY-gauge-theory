import TargetChargedProduct.Drift
import TargetChargedProduct.Units

/-! The exact signed charge pair on a common hierarchy, with separate drift, shape and volume bounds. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

/-- Index zero is the fixed reference level. All bounds refer to one
trajectory. The size of the torus is in lattice sites. -/
structure Schedule where
  s : Scales
  x : ℝ
  sites : ℕ → ℕ
  β : ℕ → ℝ
  c : ℕ → ℝ
  h : ℕ → ℝ
  M : ℕ → Plane
  a : ℕ → ℝ
  b : ℕ → ℝ
  beta_pos : ∀ i, 0 < β i
  h_pos : ∀ i, 0 < h i
  stationary : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
    |c i - c 0 - slope * Real.log (s.r 0 / s.r i)| ≤
      B * (1 + Real.log (referenceSize s x i) ^ (1/100 : ℝ))
  band : ∃ D : ℝ, ∀ᶠ i in atTop, |β i - c i| ≤ D * slow s x i
  size : ∀ᶠ i in atTop, ⌈Real.log (referenceSize s x i)^2⌉₊^2 ≤ sites i
  signed_block : ∀ i, converted s.r h M i = exchange (a i) (b i)
  mass_lower : ∀ i, 3/4 ≤ a i + b i
  other_lower : ∀ i, 3/4 ≤ a i - b i
  log_error : ∃ B : ℝ, ∀ᶠ i in atTop, ∀ q, ∀ e : i ≤ q,
    |drift β (a+b) ⟨i,q,e⟩| ≤ B * cost s x (fun k => (sites k : ℝ)) i
  shape : ∃ K : ℝ, ∀ᶠ i in atTop, ∀ q, ∀ e : i ≤ q, ∀ j k,
    ‖comparison (converted s.r h M) (a+b) ⟨i,q,e⟩ j k - (1 : Plane) j k‖ ≤
      K / referenceSize s x i

variable (S : Schedule)

theorem Schedule.asymptotic :
    Tendsto (fun n => S.β n / logSize S.s n) atTop (𝓝 slope) := by
  obtain ⟨_,h,u⟩ := S.stationary
  obtain ⟨_,v⟩ := S.band
  exact physical_slope h u v

theorem Schedule.regular (i : ℕ) :
    (converted S.s.r S.h S.M i).det ≠ 0 := by
  rw [S.signed_block]
  exact exchange_regular (S.mass_lower i) (S.other_lower i)

theorem Schedule.limiting :
    ∃ D : Plane, D.det ≠ 0 ∧
      Tendsto (normalizedProduct (converted S.s.r S.h S.M) S.β) atTop (𝓝 D) := by
  obtain ⟨_,hd⟩ := S.log_error
  obtain ⟨_,hk⟩ := S.shape
  refine normalized_limit S.beta_pos (m := S.a+S.b) ?_ S.regular (drift_limit ?_ hd)
    (mix_limit hk)
  · intro i
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) (S.mass_lower i)
  filter_upwards [S.size] with i hi
  exact ceil_side (by exact_mod_cast hi)

#print axioms TargetReconstruction.ShortTest.Charged.Schedule.limiting

end
end TargetReconstruction.ShortTest.Charged
