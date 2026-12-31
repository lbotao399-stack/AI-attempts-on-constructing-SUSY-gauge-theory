import ChargeLimit.WardByParts
import ChargeLimit.WardCentered

/-! Commutation of the wave cutoff with directional derivatives
with exactly the time factor of the Wick-rotated current. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (partial_eq partial_compact)
open Tubes FourierTransform LineDeriv
open scoped Real FourierTransform ComplexConjugate
variable {s : ℝ} {f : Test}

theorem wave_derivative (n : ℕ) (hf : HasCompactSupport (⇑f)) (μ : Fin 4) :
    time μ • waveTest n (partial_compact hf μ) =
      partialTest (waveTest n hf) μ := by
  change time μ • 𝓕 (integralWave (node_pos n) (partial_compact hf μ)) =
    ∂_{axisVector μ} (𝓕 (integralWave (node_pos n) hf))
  rw [SchwartzMap.lineDerivOp_fourier_eq,
    ← FourierTransform.fourier_smul]
  apply congrArg (𝓕 ·)
  have h : (inner ℝ · (axisVector μ)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (axisVector μ)).hasTemperateGrowth
  ext p
  rw [smul_apply,smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply h,differentiated_wave (node_pos n) hf]
  rw [axisVector,EuclideanSpace.inner_single_right,one_mul,conj_trivial,real_smul,
    smul_eq_mul,smul_eq_mul,multiplier]
  linear_combination -((2*π*Complex.I) * (p μ:ℂ) * integralWave (node_pos n) hf p) *
    clock_time μ

lemma advance_partial (t : ℝ) (f : Test) (μ : Fin 4) :
    advance t (partialTest f μ) = partialTest (advance t f) μ := by
  ext x
  rw [advance_apply,partial_eq,partial_eq]
  have hd := (f.differentiableAt (x:=x - Tubes.tick t)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const (Tubes.tick t))
  exact (congrArg (fun M : X →L[ℝ] ℂ => M (axisVector μ)) hd.fderiv).symm

private lemma same {u v : Test} (n : ℕ) (hu : HasCompactSupport (⇑u))
    (hv : HasCompactSupport (⇑v)) (e : u = v) : waveTest n hu = waveTest n hv := by
  subst v
  rfl

lemma shifted_derivative (t : ℝ) (n : ℕ) (hf : HasCompactSupport (⇑f)) (μ : Fin 4) :
    time μ • wave t n (partial_compact hf μ) = partialTest (wave t n hf) μ := by
  unfold wave
  rw [same n _ (partial_compact (advance_compact (-t) hf) μ) (advance_partial _ _ _),
    wave_derivative]

end ChargeLimit.LatticeWard
