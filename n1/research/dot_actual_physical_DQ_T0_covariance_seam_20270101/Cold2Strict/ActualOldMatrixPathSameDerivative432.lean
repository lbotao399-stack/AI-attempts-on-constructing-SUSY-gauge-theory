import ActualOldDirectReferenceDQCore432
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! A scalar-entry differentiable actual matrix map gives the
same original TVS matrix derivative on two curves with identical
base and tangent. No choice of matrix norm or derivative. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
theorem actualOldMatrixPathSameDerivative432
    (F:E→Mat2)(p q:ℝ→E)(x v:E)(d:Mat2)
    (hp0:p 0=x)(hq0:q 0=x)
    (hp:HasDerivAt p v 0)(hq:HasDerivAt q v 0)
    (hF:∀i j:Fin 2,DifferentiableAt ℝ (fun w=>F w i j) x)
    (hd:HasDerivAt (fun t=>F (q t)) d 0):
    HasDerivAt (fun t=>F (p t)) d 0:=by
  rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS] at hd ⊢
  apply Asymptotics.isLittleOTVS_pi.mpr
  intro i
  apply Asymptotics.isLittleOTVS_pi.mpr
  intro j
  have hEntryQ:HasDerivAt (fun t=>F (q t) i j) (d i j) 0:=by
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
    exact (Asymptotics.isLittleOTVS_pi.mp (Asymptotics.isLittleOTVS_pi.mp hd i)) j
  have hfd:HasFDerivAt (fun w=>F w i j) (fderiv ℝ (fun w=>F w i j) x) x:=
    (hF i j).hasFDerivAt
  have hQ:=hfd.comp_hasDerivAt_of_eq 0 hq hq0.symm
  have hP:=hfd.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have he:(fderiv ℝ (fun w=>F w i j) x) v=d i j:=
    hQ.deriv.symm.trans hEntryQ.deriv
  rw [he] at hP
  rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS] at hP
  exact hP
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldMatrixPathSameDerivative432
