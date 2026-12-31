import TargetShortDistance.Tests

/-! Normalized compact Schwartz tests with explicitly controlled time support. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

def width (p : ℕ) : ℝ := (p + 4 : ℝ)⁻¹

theorem width_pos (p : ℕ) : 0 < width p := by unfold width; positivity

theorem width_le (p : ℕ) : width p ≤ 1/4 := by
  rw [width,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (by positivity))

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun n => le_add_of_nonneg_right (show (0:ℝ) ≤ 4 by norm_num)) tendsto_natCast_atTop_atTop)

def bump (p : ℕ) (z : Space) : ContDiffBump z :=
  ⟨width p / 2,width p,half_pos (width_pos p),half_lt_self (width_pos p)⟩

def weight (p : ℕ) (z : Space) := (bump p z).normed volume

theorem weight_cont (p : ℕ) (z : Space) : Continuous (weight p z) :=
  (bump p z).continuous_normed

theorem weight_nonneg (p : ℕ) (z x : Space) : 0 ≤ weight p z x :=
  (bump p z).nonneg_normed x

theorem weight_integral (p : ℕ) (z : Space) : ∫ x, weight p z x = 1 :=
  (bump p z).integral_normed

theorem weight_support (p : ℕ) (z : Space) :
    tsupport (weight p z) = Metric.closedBall z (width p) := (bump p z).tsupport_normed_eq

theorem complex_compact (p : ℕ) (z : Space) :
    HasCompactSupport (Complex.ofReal ∘ weight p z) :=
  (bump p z).hasCompactSupport_normed.comp_left Complex.ofReal_zero

def testAt (p : ℕ) (z : Space) : Test :=
  (complex_compact p z).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bump p z).contDiff_normed)

theorem testAt_apply (p : ℕ) (z x : Space) : testAt p z x = (weight p z x : ℂ) := rfl

theorem testAt_compact (p : ℕ) (z : Space) : HasCompactSupport (testAt p z) :=
  complex_compact p z

theorem testAt_integral (p : ℕ) (z : Space) : ∫ x, testAt p z x = 1 := by
  simp_rw [testAt_apply]
  rw [integral_complex_ofReal,weight_integral,Complex.ofReal_one]

theorem testAt_support (p : ℕ) (z : Space) :
    tsupport (testAt p z) = Metric.closedBall z (width p) := by
  rw [← weight_support p z]
  unfold tsupport
  congr 1
  ext x
  simp only [Function.mem_support,testAt_apply,Complex.ofReal_ne_zero]

theorem narrow {p : ℕ} {z x : Space} (h : x ∈ tsupport (testAt p z)) :
    |x 3 - z 3| ≤ 1/4 := by
  rw [testAt_support,Metric.mem_closedBall,dist_eq_norm] at h
  have hc := PiLp.norm_apply_le (x - z) 3
  rw [PiLp.sub_apply,Real.norm_eq_abs] at hc
  exact (hc.trans h).trans (width_le p)

end
end TargetReconstruction.ShortTest
