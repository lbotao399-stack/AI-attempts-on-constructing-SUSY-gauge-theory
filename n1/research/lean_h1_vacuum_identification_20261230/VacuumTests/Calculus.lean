import VacuumTests.Primitive

/-! The one-variable antiderivative in the original bounded Borel functional calculus. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}

variable {r : FourMomentum → ℝ} (hm : Measurable r) (hr : ∀ p, 0 ≤ r p)

include hm hr in
theorem primitive_symbol {z : ℂ} (hz : z ∈ upperEdge) :
    BoundedSymbol (fun p => primitive (r p) z) := by
  refine ⟨?_,‖z‖,fun p => primitive_bound (hr p) hz⟩
  unfold primitive wave
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const
    (by fun_prop)

include hm hr in
theorem wave_symbol {z : ℂ} (hz : z ∈ upperEdge) :
    BoundedSymbol (fun p => wave (r p) z) := by
  refine ⟨?_,1,fun p => wave_norm (hr p) hz⟩
  unfold wave
  fun_prop

omit [CompleteSpace H] in
include hm hr in
theorem spectral_deriv (S : JointSpectrum H) (v : H) {z : ℂ} (hz : z ∈ upperEdge) :
    HasDerivWithinAt (fun w => S.read (fun p => primitive (r p) w) v)
      (S.read (fun p => wave (r p) z) v) upperEdge z := by
  let U := upperEdge \ {z}
  let f (w : ℂ) (p : FourMomentum) := if w ∈ U then slope (primitive (r p)) z w else 0
  have bound (w : ℂ) (p : FourMomentum) : ‖f w p‖ ≤ 1 := by
    by_cases h : w ∈ U
    · simp only [f,if_pos h]
      exact primitive_slope (hr p) hz h
    · simp [f,h]
  have b (w : ℂ) : BoundedSymbol (f w) := by
    refine ⟨?_,1,bound w⟩
    by_cases h : w ∈ U
    · simp only [f,if_pos h,slope_def_module]
      exact measurable_const.smul ((primitive_symbol hm hr h.1).1.sub
        (primitive_symbol hm hr hz).1)
    · simp only [f,if_neg h]
      exact measurable_const
  have d (p : FourMomentum) :
      Tendsto (fun w => f w p) (𝓝[U] z) (𝓝 (wave (r p) z)) := by
    refine (hasDerivWithinAt_iff_tendsto_slope.mp
      (primitive_deriv (r p) z).hasDerivWithinAt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (if_pos hw).symm
  have h := S.strong f _ b (wave_symbol hm hr hz) (K := 1+1)
    (fun w p => (norm_sub_le _ _).trans (add_le_add (bound w p) (wave_norm (hr p) hz))) d v
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [f,if_pos (show w ∈ U from hw),slope_def_module,smul_eq_mul]
  rw [S.scale _ ((primitive_symbol hm hr hw.1).diff (primitive_symbol hm hr hz)),
    S.sub (primitive_symbol hm hr hw.1) (primitive_symbol hm hr hz),
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply]

#print axioms XuGap.VacuumTests.primitive_symbol
#print axioms XuGap.VacuumTests.wave_symbol
#print axioms XuGap.VacuumTests.spectral_deriv

end XuGap.VacuumTests
