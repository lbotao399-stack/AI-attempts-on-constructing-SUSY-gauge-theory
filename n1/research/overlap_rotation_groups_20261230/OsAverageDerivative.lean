import OsLine
import OsConvolution

/-!
# Differentiation of the averaged orbit at arbitrary real time
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open scoped ContDiff Convolution
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {V : ℝ → H ≃ₗᵢ[ℂ] H} {f : ℝ → ℂ}

theorem derivative_at_zero (p : Line V) (b : ContDiff ℝ 1 f) (d : HasCompactSupport f) (v : H) :
    HasDerivAt (fun t => V t (average V f v)) (-(average V (deriv f) v)) 0 := by
  have j := d.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℂ)
    (μ := volume) b (((p.strong v).comp continuous_neg).locallyIntegrable) 0
  change HasDerivAt (f ⋆[ContinuousLinearMap.lsmul ℝ ℂ] (fun s => V (-s) v))
    ((deriv f ⋆[ContinuousLinearMap.lsmul ℝ ℂ] (fun s => V (-s) v)) 0) 0 at j
  rw [average_convolution p b.continuous d,average_convolution p (b.continuous_deriv le_rfl)
    d.deriv] at j
  have a := j.scomp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (neg_zero.symm)
  simpa only [Function.comp_def,neg_neg,neg_zero,p.zero,neg_smul,one_smul] using a

theorem average_derivative : AverageClaim := by
  intro H _ _ _ V p f b d v
  refine ⟨average_integrable p b.continuous d v,?_⟩
  intro s
  rw [← map_neg]
  exact derivative_translate p (derivative_at_zero p b d v) s

#print axioms OsReflection.derivative_at_zero
#print axioms OsReflection.average_derivative
end OsReflection
