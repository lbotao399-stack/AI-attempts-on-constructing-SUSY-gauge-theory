import SchwartzKernel.Atom

/-! # Windows

A smooth function with compact support as a Schwartz function, and a window `g` with `∫ g² = 1`. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology

open MeasureTheory Filter Complex

namespace SchwartzKernel

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth function with compact support is a Schwartz function. -/
def ofCompact (φ : V → ℂ) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : 𝓢(V, ℂ) where
  toFun := φ
  smooth' := h
  decay' k n := by
    have c : Continuous fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n φ x‖ :=
      (continuous_norm.pow k).mul (h.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    have s : HasCompactSupport fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n φ x‖ := (hc.iteratedFDeriv n).norm.mul_left
    obtain ⟨C, hC⟩ := s.exists_bound_of_continuous c
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

theorem ofCompact_apply (φ : V → ℂ) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (x : V) : ofCompact φ h hc x = φ x := rfl

end

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- There is a window. -/
theorem exists_window : ∃ g : 𝓢(V, ℂ), HasCompactSupport g ∧ ∫ x, g x * g x = 1 := by
  let φ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  have c : Continuous fun x => φ x * φ x := φ.continuous.mul φ.continuous
  have I : 0 < ∫ x, φ x * φ x := by
    refine c.integral_pos_of_hasCompactSupport_nonneg_nonzero (φ.hasCompactSupport.mul_left) (fun x => mul_self_nonneg _) (x := 0) ?_
    have : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    rw [this]; norm_num
  set r := ∫ x, φ x * φ x with hr
  have hs : ContDiff ℝ ∞ fun x => (((√r)⁻¹ * φ x : ℝ) : ℂ) := ofRealCLM.contDiff.comp (contDiff_const.mul φ.contDiff)
  have hc : HasCompactSupport fun x => (((√r)⁻¹ * φ x : ℝ) : ℂ) :=
    (φ.hasCompactSupport.mul_left (f := fun _ => (√r)⁻¹)).comp_left (g := fun t : ℝ => (t : ℂ)) ofReal_zero
  refine ⟨ofCompact _ hs hc, hc, ?_⟩
  simp only [ofCompact_apply]
  have e : ∀ x, (((√r)⁻¹ * φ x : ℝ) : ℂ) * (((√r)⁻¹ * φ x : ℝ) : ℂ) = ((r⁻¹ * (φ x * φ x) : ℝ) : ℂ) := fun x => by
    rw [← ofReal_mul]; congr 1
    have : (√r)⁻¹ * (√r)⁻¹ = r⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt I.le]
    rw [← this]; ring
  simp_rw [e]
  rw [integral_complex_ofReal, integral_const_mul, ← hr, inv_mul_cancel₀ I.ne', ofReal_one]

end SchwartzKernel
