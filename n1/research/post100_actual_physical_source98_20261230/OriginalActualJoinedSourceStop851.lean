import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

/-! Exact original physical component coarsening and one held bank stop.
A product conditional law is used only when the actual old conditional
components are genuinely disjoint; the active-bank formula may depend
jointly on both external variables and is not factorized. -/
namespace XuGap.ActualJoinedSourceStop851
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ:Measure X)(ν:Measure Y) [SFinite μ] [SFinite ν]

theorem actual_disjoint_component_coarsening (f:X→ℂ)(g:Y→ℂ):
    (∫ x,f x ∂μ)*(∫ y,g y ∂ν)=∫ z:X×Y,f z.1*g z.2 ∂μ.prod ν :=
  (integral_prod_mul f g).symm

/-- Active other-bank variable y remains held in the exact coefficient.
No product of marginal bank moments is claimed. -/
def stopBank (f:X×Y→ℂ):Y→ℂ:=fun y=>∫ x,f (x,y) ∂μ
theorem exact_bank_stop (f:X×Y→ℂ)(hf:Integrable f (μ.prod ν)):
    (∫ z,f z ∂μ.prod ν)=∫ y,stopBank μ f y ∂ν:=by
  exact integral_prod_symm _ hf

/-- A genuine fixed supported finite coefficient register is integrated
linearly at one actual bank stop. All still-held y dependence remains. -/
theorem stopBank_named_readout {J:Type*}[Fintype J]
    (f:J→X×Y→ℂ)(a:J→ℂ)(y:Y)
    (hf:∀ j,Integrable (fun x=>f j (x,y)) μ):
    stopBank μ (fun z=>∑ j,a j*f j z) y =
      ∑ j,a j*stopBank μ (f j) y:=by
  unfold stopBank
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _=>integral_const_mul (a j) _
  · exact fun j _=>(hf j).const_mul _

/-- If an active subset lacks the stopped-bank name, its exact coefficient
is independent of that external variable, and probability normalization
removes the empty bank without losing any actual coefficient. -/
theorem stopBank_absent [IsProbabilityMeasure μ](g:Y→ℂ)(y:Y):
    stopBank μ (fun z=>g z.2) y=g y:=by
  simp [stopBank]
end
end XuGap.ActualJoinedSourceStop851
#print axioms XuGap.ActualJoinedSourceStop851.actual_disjoint_component_coarsening
#print axioms XuGap.ActualJoinedSourceStop851.exact_bank_stop
#print axioms XuGap.ActualJoinedSourceStop851.stopBank_named_readout
#print axioms XuGap.ActualJoinedSourceStop851.stopBank_absent
