import OsGeneratorClaim

/-!
# The orbit of an averaged vector is a reflected convolution
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open scoped ContDiff Convolution
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {V : ℝ → H ≃ₗᵢ[ℂ] H} {f : ℝ → ℂ}

theorem average_integrable (p : Line V) (b : Continuous f) (d : HasCompactSupport f)
    (v : H) : Integrable (fun s => f s • V s v) :=
  (b.smul (p.strong v)).integrable_of_hasCompactSupport (d.smul_right (f' := fun s => V s v))

variable [CompleteSpace H]

theorem average_convolution (p : Line V) (b : Continuous f) (d : HasCompactSupport f)
    (v : H) :
    (f ⋆[ContinuousLinearMap.lsmul ℝ ℂ] (fun s => V (-s) v)) =
      (fun t => V (-t) (average V f v)) := by
  funext t
  have j := (V (-t)).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (average_integrable p b d v)
  refine Eq.trans ?_ j
  rw [MeasureTheory.convolution_def]
  apply integral_congr_ae
  refine Eventually.of_forall ?_
  intro s
  change f s • V (-(t-s)) v = V (-t) (f s • V s v)
  rw [map_smul,← p.add,neg_sub,sub_eq_add_neg,add_comm]

theorem average_regular (p : Line V) (b : ContDiff ℝ ∞ f) (d : HasCompactSupport f)
    (v : H) : average V f v ∈ regularVectors V := by
  have j := d.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℂ)
    (μ := volume) b (((p.strong v).comp continuous_neg).locallyIntegrable)
  change ContDiff ℝ ∞ (f ⋆[ContinuousLinearMap.lsmul ℝ ℂ] (fun s => V (-s) v)) at j
  rw [average_convolution p b.continuous d] at j
  have u := j.comp (contDiff_id.neg : ContDiff ℝ ∞ (fun t : ℝ => -t))
  change ContDiff ℝ ∞ (fun t => V t (average V f v))
  simpa only [Function.comp_def,neg_neg] using u

#print axioms OsReflection.average_integrable
#print axioms OsReflection.average_convolution
#print axioms OsReflection.average_regular
end OsReflection
