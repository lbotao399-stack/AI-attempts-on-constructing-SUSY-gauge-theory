import ActualOldSelectedBorelDerivative432
import ActualOldMatrixBorelInstances432
import ActualOldDirectReferenceDQCore432

/-! Actual selected derivative in the original matrix TVS is
Borel by scalar coefficient slope limits. Genuine original
derivative on S is assumed, no derivative of a Borel mask.
Outside S the returned value is literally zero. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable
variable {K:Type*}[MeasurableSpace K]

theorem actualOldSelectedMatrixDerivativeBorel432(G:K→ℝ→Mat2)(S:Set K)(hS:MeasurableSet S)
    (hG:∀t:ℝ,Measurable (fun k=>G k t))
    (hderiv:∀k∈S,∃d:Mat2,HasDerivAt (G k) d 0):
    Measurable (fun k=>if k∈S then deriv (G k) 0 else 0):=by
  have hent:∀k∈S,∀i j:Fin 2,HasDerivAt (fun t=>G k t i j) (deriv (G k) 0 i j) 0:=by
    intro k hk i j
    obtain ⟨d,hd⟩:=hderiv k hk
    have hfd:=hasDerivAt_iff_hasFDerivAt.mp hd
    have hdEq:deriv (G k) 0=d:=by
      unfold deriv
      rw [hfd.fderiv]
      simp
    have hEq:=congrArg (fun M:Mat2=>M i j) hdEq
    have he:HasDerivAt (fun t=>G k t i j) (d i j) 0:=by
      rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS] at hd ⊢
      exact (Asymptotics.isLittleOTVS_pi.mp (Asymptotics.isLittleOTVS_pi.mp hd i)) j
    exact hEq.symm ▸ he
  let Q':=fun k=>if k∈S then deriv (G k) 0 else 0
  change Measurable Q'
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  have hEnt:∀t:ℝ,Measurable (fun k=>G k t i j):=fun t=>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hG t))
  have hdiff:∀k∈S,DifferentiableAt ℝ (fun t=>G k t i j) 0:=fun k hk=>
    (hent k hk i j).differentiableAt
  have hm:=actualOldSelectedBorelDerivative432 (fun k t=>G k t i j) S hS hEnt hdiff
  have he:(fun k=>Q' k i j)=(fun k=>if k∈S then deriv (fun t=>G k t i j) 0 else 0):=by
    funext k
    by_cases hk:k∈S
    · simp only [Q',if_pos hk]
      exact (hent k hk i j).deriv.symm
    · simp [Q',hk]
  rw [he]
  exact hm

theorem actualOldSelectedMatrixColorCoeffBorel432(F:K→Mat2)(hF:Measurable F)(a:Fin 3):
    Measurable (fun k=>colorCoeff (F k) a):=by
  have hm:Measurable (fun k=>colorBasis a*F k):=measurable_const.mul hF
  have ht:Measurable (fun k=>Matrix.trace (colorBasis a*F k)):=
    continuous_id.matrix_trace.measurable.comp hm
  unfold colorCoeff traceReal
  exact measurable_const.mul (Complex.continuous_re.measurable.comp ht)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSelectedMatrixDerivativeBorel432
#print axioms Step17Source.Occupied.HardTwo.actualOldSelectedMatrixColorCoeffBorel432
