import XuGap.ActualU1GaugeAdmissionU01
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Complex.Basic
namespace XuGap.ActualU1GaugeContinuityU01
noncomputable section
open MeasureTheory
open ActualFiniteSU2OverlapU01
theorem fundamental_continuous : Continuous fundamental := 
  continuous_subtype_val.comp continuous_subtype_val
theorem traceReal_continuous : Continuous traceReal := by
  unfold traceReal Matrix.trace
  fun_prop
theorem cutoffBump_continuous : Continuous cutoffBump := by
  have he : cutoffBump=fun u=>expNegInvGlue (1-(240:ℝ)^2*(2-traceReal u)) := by
    funext u
    unfold cutoffBump expNegInvGlue
    split_ifs with h1 h2 h2 <;> first | rfl | linarith
  rw [he]
  exact (expNegInvGlue.contDiff (n:=0)).continuous.comp (continuous_const.sub
    (continuous_const.mul (continuous_const.sub traceReal_continuous)))
theorem collar_continuous : Continuous collar := by
  have hf : Continuous (Function.uncurry (fun (u:Mat2) (v:SU2) =>
    cutoffBump (fundamental v)*cutoffBump (star u*fundamental v))) := by
    apply (cutoffBump_continuous.comp (fundamental_continuous.comp continuous_snd)).mul
    exact cutoffBump_continuous.comp
      (continuous_fst.matrix_conjTranspose.mul (fundamental_continuous.comp continuous_snd))
  letI : LocallyCompactSpace Mat2 := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  have hc := continuous_parametric_integral_of_continuous (μ:=gaugeHaar) hf isCompact_univ
  have hc' : Continuous (fun x : Mat2 => ∫ y : SU2, cutoffBump (fundamental y) * cutoffBump (star x * fundamental y) ∂gaugeHaar) := by
    simpa only [MeasureTheory.Measure.restrict_univ] using hc
  unfold collar
  convert hc' using 1
theorem plaquette_continuous {n:ℕ} [NeZero n] (x:Site n) (μ ν:Fin 4) :
    Continuous (fun U:Config n=>plaquette U x μ ν) := by
  unfold plaquette
  have F (l : Link n) : Continuous (fun U:Config n=>fundamental (U l)) :=
    fundamental_continuous.comp (continuous_apply l)
  exact (((F _).mul (F _)).mul (F _).matrix_conjTranspose).mul (F _).matrix_conjTranspose
theorem gaugeDensity_continuous {n:ℕ} [NeZero n] (β:ℝ) : 
    Continuous (gaugeDensity (n:=n) β) := by
  unfold gaugeDensity
  apply continuous_finsetProd
  intro x _
  apply continuous_finsetProd
  intro μ _
  apply continuous_finsetProd
  intro ν _
  by_cases h:μ<ν
  · simp only [if_pos h,plaquetteWeight]
    exact (Real.continuous_exp.comp (continuous_const.mul
      (traceReal_continuous.comp (plaquette_continuous x μ ν)))).mul
      (collar_continuous.comp (plaquette_continuous x μ ν))
  · simp only [if_neg h]
    exact continuous_const
end
end XuGap.ActualU1GaugeContinuityU01
