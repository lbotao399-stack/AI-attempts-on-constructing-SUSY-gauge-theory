import ActualLemma11UsedMarginalExtraction432
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual normalized original selected Gaussian joint Borel
density when previous held chart varies. The used coordinate
roster is fixed. Precision is the same actual principal
covariance inverse divided by y, supplied by the previous
physical chart; no independent Gaussian parameter. -/
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.MagneticGrid Matrix MeasureTheory
open scoped BigOperators
noncomputable section
variable {I Z:Type}[Fintype I][DecidableEq I][MeasurableSpace Z]

theorem actualComplexDensity_jointMeasurable432
    (Q:Z→Matrix I I ℝ)(hQ:∀v,(Q v).PosDef)
    (hM:∀i j,Measurable (fun v=>Q v i j))
    (β:ℂ)(hβ:0<β.re):
    Measurable (fun p:Z×(I→ℝ)=>actualComplexDensity (Q p.1) β p.2):=by
  classical
  have hDet:Measurable (fun v:Z=>(Q v).det):=by
    unfold Matrix.det
    apply Finset.measurable_sum
    intro e _
    exact measurable_const.mul (Finset.measurable_prod _ (fun i _=>hM (e i) i))
  have hPart:Measurable (fun v:Z=>originalComplexPartition944 (Q v) β):=by
    simp_rw [fun v=>actualComplexPartitionExact (Q v) (hQ v) β hβ]
    exact (Complex.measurable_ofReal.comp (Real.measurable_sqrt.comp hDet).inv).mul
      measurable_const
  have hQuad:Measurable (fun p:Z×(I→ℝ)=>originalRealQuadratic944 (Q p.1) p.2):=by
    unfold originalRealQuadratic944
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial]
    apply Finset.measurable_sum
    intro i _
    have hi:Measurable (fun p:Z×(I→ℝ)=>p.2 i):=(measurable_pi_apply i).comp measurable_snd
    apply hi.mul
    apply Finset.measurable_sum
    intro j _
    exact ((hM i j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)
  unfold actualComplexDensity
  exact (Complex.measurable_exp.comp
    ((measurable_const.mul (Complex.measurable_ofReal.comp hQuad)).div_const 2)).div
      (hPart.comp measurable_fst)

/-- The entire actual selected coefficient F is integrated
against ONE actual scalar weight and ONE normalized used
density. Joint Borel reading in previous held parameter
and local centered Z gives measurable previous-stage bank
entry, even though Gaussian precision changes with that
held parameter. Integrability for physical equality is
supplied separately by the original full incident price. -/
theorem actualPreviousUsedCoefficient_measurable432
    (Q:Z→Matrix I I ℝ)(hQ:∀v,(Q v).PosDef)
    (hM:∀i j,Measurable (fun v=>Q v i j))
    (β:ℂ)(hβ:0<β.re)
    (F weight:Z×(I→ℝ)→ℂ)(hF:Measurable F)(hW:Measurable weight):
    Measurable (fun v:Z=>∫ z:I→ℝ,
      F (v,z)*weight (v,z)*actualComplexDensity (Q v) β z):=by
  have hJoint:= (hF.mul hW).mul
    (actualComplexDensity_jointMeasurable432 Q hQ hM β hβ)
  exact hJoint.integral_prod_right

end
end Step17Source.Occupied.HardTwo
