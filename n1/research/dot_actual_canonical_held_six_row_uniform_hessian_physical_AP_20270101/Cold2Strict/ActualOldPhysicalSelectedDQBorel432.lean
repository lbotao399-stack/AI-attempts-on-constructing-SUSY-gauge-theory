import ActualOldPhysicalBorelProtectedGerm432
import ActualOldSelectedBorelDerivative432
import ActualOldDirectPredictorMeanPositive432

/-! Literal original direct DQ Borel coefficient on the genuine
selected strict mean branch. Same fixed geometry, Borel zL/zR
and true original germ; no hDeriv callback and no mask derivative. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K:Type*}[MeasurableSpace K]

theorem actualOldPhysicalColorCoeffBorel432(F:K→Mat2)(hF:Measurable F)(a:Fin 3):
    Measurable (fun k=>colorCoeff (F k) a):=by
  have hm:Measurable (fun k=>colorBasis a*F k):=measurable_const.mul hF
  have ht:Measurable (fun k=>Matrix.trace (colorBasis a*F k)):=
    continuous_id.matrix_trace.measurable.comp hm
  unfold colorCoeff traceReal
  exact measurable_const.mul (Complex.continuous_re.measurable.comp ht)

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

theorem actualOldPhysicalSelectedDQBorel432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (U:K→Config N.val)(zL zR:K→FrameVec I)
    (hU:Measurable U)(hL:Measurable zL)(hR:Measurable zR)
    (q:ActualOldDirectCol432 N)(a:Fin 3)(S:Set K)(hS:MeasurableSet S)
    (hn:∀k∈S,actualOldDirectReferencePredictorMatrix432 N (U k)
      {D with zL:=zL k,zR:=zR k}≠0):
    Measurable (fun k=>if k∈S then
      actualOldDirectReferenceDQValue432 N (U k) {D with zL:=zL k,zR:=zR k} a q
      else 0):=by
  classical
  let G:=fun k t=>actualOldDirectReferencePredictorGerm432 N (U k)
    {D with zL:=zL k,zR:=zR k} q t
  have hG:∀t,Measurable (fun k=>G k t):=actualOldDirectReferenceGermBorel432 N D U zL zR hU hL hR q
  have hderiv:∀k∈S,∃d:Mat2,HasDerivAt (G k) d 0:=by
    intro k hk
    let Dk:ActualFirstProtectedBondRecord432 N (I:=I) L J:={D with zL:=zL k,zR:=zR k}
    obtain ⟨d,hd⟩:=actualOldDirectProtectedGermDerivative432 N (U k) Dk (actualOldDirectFrameInput432 N q)
      (actualOldDirectProtectedMeanPositive432 N (U k) Dk (actualOldDirectFrameInput432 N q) (hn k hk))
    refine ⟨d,?_⟩
    change HasDerivAt (actualOldDirectReferencePredictorGerm432 N (U k) Dk q) d 0
    rw [actualOldDirectReferenceGermEq432]
    exact hd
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
  have hQ':Measurable Q':=by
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
  let Q:=fun k=>actualOldDirectReferencePredictorMatrix432 N (U k) {D with zL:=zL k,zR:=zR k}
  have hQ:Measurable Q:=by
    simpa only [G,actualOldDirectReferenceGermAtZero432] using hG 0
  have hM:Measurable (fun k=>Q' k*star (Q k)):=hQ'.mul (continuous_star.measurable.comp hQ)
  have he:(fun k=>if k∈S then actualOldDirectReferenceDQValue432 N (U k)
      {D with zL:=zL k,zR:=zR k} a q else 0)=
        fun k=>colorCoeff (Q' k*star (Q k)) a:=by
    funext k
    by_cases hk:k∈S
    · simp [hk,Q',Q,G,actualOldDirectReferenceDQValue432]
    · simp [hk,Q',colorCoeff,traceReal]
  rw [he]
  exact actualOldPhysicalColorCoeffBorel432 _ hM a
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalSelectedDQBorel432
