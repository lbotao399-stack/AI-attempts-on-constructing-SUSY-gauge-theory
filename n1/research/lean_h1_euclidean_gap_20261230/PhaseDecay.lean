import XuGap.TimeFrequency
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Algebra.Field

/-!
# The Riemann-Lebesgue conclusion in the H1 time convention
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Real FourierTransform
namespace XuGap

theorem phase_decay (μ : Measure ℝ) [IsFiniteMeasure μ] (h : μ ≪ volume) :
    Tendsto (fun t : ℝ => ∫ E, timePhase t E ∂μ) (cocompact ℝ) (𝓝 0) := by
  let f := fun E : ℝ => ((μ.rnDeriv volume E).toReal : ℂ)
  let c : ℝ := -1/(2*Real.pi)
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (by positivity)
  have rl := (Real.tendsto_integral_exp_smul_cocompact f).comp
    (tendsto_cocompact_mul_left₀ hc)
  refine rl.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply]
  rw [← integral_rnDeriv_smul (f := timePhase t) h]
  apply integral_congr_ae
  filter_upwards with E
  change 𝐞 (-(E * (c*t))) • f E = _
  have e : 2*Real.pi * (-(E*(c*t))) = E*t := by
    unfold c
    field_simp
  rw [Circle.smul_def,Real.fourierChar_apply,e,smul_eq_mul,timePhase,
    Complex.real_smul,mul_comm]

#print axioms XuGap.phase_decay
end XuGap
