import ActualOldNativeAffineSignedT0Label432
import ActualOldNativeAffineSignedWeakGauge432
import OriginalActualNativeSignedPathStokes948

/-! Exact spatial signed path transport with literal positive/negative
stored edge semantics. The physical order of the mapped coordinate route
is the original order composed with the signed axis permutation. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
set_option maxHeartbeats 500000
variable {n:ℕ}[NeZero n]

def actualOldNativeAffineSignedStep432(h:ActualOldNativeAffineChannel432):Step→Step
  | .inl i=>if h.2 i then .inl (h.1 i) else .inr (h.1 i)
  | .inr i=>if h.2 i then .inr (h.1 i) else .inl (h.1 i)

theorem actualOldNativeAffineSignedSiteRetreat432(h:ActualOldNativeAffineChannel432)
    (x:Site n)(i:Fin 4):
    actualOldNativeAffineSignedSite432 h (retreat x i)=
      if h.2 i then retreat (actualOldNativeAffineSignedSite432 h x) (h.1 i)
      else advance (actualOldNativeAffineSignedSite432 h x) (h.1 i):=by
  have q:=actualOldNativeAffineSignedSiteAdvance432 h (retreat x i) i
  rw [advance_retreat] at q
  cases hi:h.2 i
  · simp only [hi,Bool.false_eq_true,if_false] at q ⊢
    rw [q,advance_retreat]
  · simp only [hi,if_true] at q ⊢
    rw [q,retreat_advance]

theorem actualOldNativeAffineSignedStepEnd432(h:ActualOldNativeAffineChannel432)
    (x:Site n)(s:Step):
    actualOldNativeAffineSignedSite432 h (stepEnd x s)=
      stepEnd (actualOldNativeAffineSignedSite432 h x) (actualOldNativeAffineSignedStep432 h s):=by
  cases s with
  | inl i=>
    rw [stepEnd,actualOldNativeAffineSignedSiteAdvance432]
    cases hi:h.2 i <;> simp [actualOldNativeAffineSignedStep432,stepEnd,hi]
  | inr i=>
    rw [stepEnd,actualOldNativeAffineSignedSiteRetreat432]
    cases hi:h.2 i <;> simp [actualOldNativeAffineSignedStep432,stepEnd,hi]

theorem actualOldNativeAffineSignedStepUnit432(h:ActualOldNativeAffineChannel432)
    (U:Config n)(x:Site n)(s:Step):
    stepUnit (actualOldNativeAffineSignedField432 U h) x s=
      stepUnit U (actualOldNativeAffineSignedSite432 h x) (actualOldNativeAffineSignedStep432 h s):=by
  cases s with
  | inl i=>
    cases hi:h.2 i <;> simp [stepUnit,actualOldNativeAffineSignedStep432,
      actualOldNativeAffineSignedField432,actualOldNativeAffineSignedStored432,hi]
  | inr i=>
    cases hi:h.2 i <;> simp [stepUnit,actualOldNativeAffineSignedStep432,
      actualOldNativeAffineSignedField432,actualOldNativeAffineSignedStored432,
      actualOldNativeAffineSignedSiteRetreat432,hi,retreat_advance]

theorem actualOldNativeAffineSignedEndPath432(h:ActualOldNativeAffineChannel432)
    (x:Site n)(p:List Step):
    actualOldNativeAffineSignedSite432 h (endSigned x p)=
      endSigned (actualOldNativeAffineSignedSite432 h x) (p.map (actualOldNativeAffineSignedStep432 h)):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [endSigned,List.map_cons,ih,actualOldNativeAffineSignedStepEnd432]

theorem actualOldNativeAffineSignedTransportPath432(h:ActualOldNativeAffineChannel432)
    (U:Config n)(x:Site n)(p:List Step):
    signedTransport (actualOldNativeAffineSignedField432 U h) x p=
      signedTransport U (actualOldNativeAffineSignedSite432 h x) (p.map (actualOldNativeAffineSignedStep432 h)):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [signedTransport,List.map_cons,ih,actualOldNativeAffineSignedStepUnit432,
      actualOldNativeAffineSignedStepEnd432]

theorem actualOldNativeAffineSignedAxisRoute432(h:ActualOldNativeAffineChannel432)
    (i:Fin 4)(z:ℤ):
    (axisRoute i z).map (actualOldNativeAffineSignedStep432 h)=
      axisRoute (h.1 i) (if h.2 i then z else -z):=by
  by_cases hz:z=0
  · subst z
    simp [axisRoute]
  · cases hs:h.2 i
    · by_cases hn:z<0
      · have hp:0< -z:=by omega
        simp [axisRoute,actualOldNativeAffineSignedStep432,hs,hn,not_lt.mpr hp.le,Int.natAbs_neg] <;> omega
      · have hp:0<z:=by omega
        simp [axisRoute,actualOldNativeAffineSignedStep432,hs,hn,show -z<0 by omega,Int.natAbs_neg] <;> omega
    · by_cases hn:z<0 <;> simp [axisRoute,actualOldNativeAffineSignedStep432,hs,hn]

theorem actualOldNativeAffineSignedOrderedRoute432(h:ActualOldNativeAffineChannel432)
    (o:FrameOrder)(z:LiftVector):
    (actualOrderedLiftRoute o z).map (actualOldNativeAffineSignedStep432 h)=
      actualOrderedLiftRoute (o.trans h.1) (actualOldNativeAffineSignedLift432 h z):=by
  simp only [actualOrderedLiftRoute,List.map_append,actualOldNativeAffineSignedAxisRoute432,
    Equiv.trans_apply,actualOldNativeAffineSignedLift432,Equiv.symm_apply_apply]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedEndPath432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedTransportPath432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedOrderedRoute432
