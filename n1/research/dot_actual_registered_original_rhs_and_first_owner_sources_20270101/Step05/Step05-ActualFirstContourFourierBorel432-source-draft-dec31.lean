import Step05ActualFirstPaperTransportBandBorel432
import Mathlib.MeasureTheory.Integral.Prod

/-! Literal first variable-m contour Fourier coefficient Borel
with moving contour parameter in the original fixed physical
momentum-box integral. No continuity asserted across a pole and
no new contour or inverse. Totalized finite matrix inverse Borel
as determinant/adjugate expression. -/
namespace Step17Source.Occupied.Marked
open MeasureTheory Matrix XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {Z I:Type*}[MeasurableSpace Z][Fintype I][DecidableEq I]

theorem actualFirstMatrixDetBorel432 (A:Z→Matrix I I ℂ)
    (hA:∀i j,Measurable (fun z=>A z i j)):
    Measurable (fun z=>(A z).det):=by
  unfold Matrix.det
  exact Finset.measurable_sum _ (fun e _=>measurable_const.mul
    (Finset.measurable_prod _ (fun i _=>hA (e i) i)))

theorem actualFirstMatrixAdjugateBorel432 (A:Z→Matrix I I ℂ)
    (hA:∀i j,Measurable (fun z=>A z i j))(i j:I):
    Measurable (fun z=>(A z).adjugate i j):=by
  simp_rw [Matrix.adjugate_apply]
  apply actualFirstMatrixDetBorel432
  intro a b
  by_cases h:a=j
  · simp [Matrix.updateRow,h]
  · simpa [Matrix.updateRow,h] using hA a b

theorem actualFirstMatrixInvBorel432 (A:Z→Matrix I I ℂ)
    (hA:∀i j,Measurable (fun z=>A z i j))(i j:I):
    Measurable (fun z=>(A z)⁻¹ i j):=by
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (actualFirstMatrixDetBorel432 A hA).inv.mul (actualFirstMatrixAdjugateBorel432 A hA i j)

variable {J:Type*}
variable (A:Z→HistMomentum→Matrix I J ℂ)

/-- Same actualFreeEndFourier formula: integrate the literal
root momentum coefficient on the existing momentum box. Borel in
external parameter follows from joint matrix coefficient Borel. -/
theorem actualFirstParametricFreeEndFourierBorel432 (d:LiftVector)(i:I)(j:J)
    (hA:Measurable (fun p:Z×(Fin 4→ℝ)=>A p.1 (fun μ=>(p.2 μ:ℂ)) i j)):
    Measurable (fun z=>actualFreeEndFourier (A z) d i j):=by
  have hExp:Measurable (fun p:Z×(Fin 4→ℝ)=>Complex.exp (-Complex.I*(dotLift p.2 d:ℂ))):=by
    apply Complex.measurable_exp.comp
    unfold dotLift
    fun_prop
  unfold actualFreeEndFourier
  exact measurable_const.mul ((hExp.mul hA).integral_prod_right (ν:=volume.restrict physicalMomentumBox))

end
end Step17Source.Occupied.Marked
