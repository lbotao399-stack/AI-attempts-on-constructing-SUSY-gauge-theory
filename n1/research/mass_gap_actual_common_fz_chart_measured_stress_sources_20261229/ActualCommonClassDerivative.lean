import XuGap.ActualFreePointWard
noncomputable section
namespace XuGap
variable {H W:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] {S:JointSpectrum H}
  (F:ContinuumFields S.resolution (Bool×W)) (K:ActualOperators8Labels F)
  (R:OriginalRealCompactTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
  (read:∀ f p w,R f p w=(F.smear (p,w) f.val).act)
  (hParity:∀ i,F.parity i=i.1)
  (q bar:Fin 2→Module.End ℂ W)
  (hq:∀ a p w,K.qLabel a (p,w)=(!p,q a w))
  (hb:∀ a p w,K.barLabel a (p,w)=(!p,bar a w))
include read hParity hq in
theorem actualCommonClassQ_read (f:OriginalRealCompactTest) (p:Bool) (i:Fin 2) (w:W):
    F.susy.undotted i p (R f p w)=descentPhase • R f (!p) (q i w):=by
  rw [read,Superalgebra.undotted,rotatedAction,LinearMap.smul_apply]
  have h:=K.qIdentity i (p,w) f.val f.property.1
  rw [hParity] at h
  have e : gradedAction (F.susy.Q i) p (F.smear (p,w) f.val).act =
      gradedDiff (F.susy.Q i) (F.smear (p,w) f.val).act p := by cases p <;> rfl
  rw [e,h,hq,←read]
include read hParity hb in
theorem actualCommonClassBar_read (f:OriginalRealCompactTest) (p:Bool) (i:Fin 2) (w:W):
    F.susy.dotted i p (R f p w)=descentPhase • R f (!p) (bar i w):=by
  rw [read,Superalgebra.dotted,rotatedAction,LinearMap.smul_apply]
  have h:=K.barIdentity i (p,w) f.val f.property.1
  rw [hParity] at h
  have e : gradedAction (F.susy.bar i) p (F.smear (p,w) f.val).act =
      gradedDiff (F.susy.bar i) (F.smear (p,w) f.val).act p := by cases p <;> rfl
  rw [e,h,hb,←read]
/-- The same common class translation action, with the actual descent phase
squared, rather than a second independent derivative registration. -/
def actualCommonClassDeriv (i j:Fin 2):Module.End ℂ W:=
  ((1/2:ℂ)*(descentPhase*descentPhase)) •
    (bar j * q i + q i * bar j)
include read hParity hq hb in
theorem actualCommonClassDeriv_read (f:OriginalRealCompactTest) (p:Bool) (i j:Fin 2) (w:W):
    F.susy.deriv i j (R f p w)=R f p (actualCommonClassDeriv q bar i j w):=by
  have h:=F.susy.descent_mixed i j p (R f p w)
  rw [actualCommonClassQ_read F K R read hParity q hq,
    map_smul,actualCommonClassBar_read F K R read hParity bar hb,
    actualCommonClassBar_read F K R read hParity bar hb,
    map_smul,actualCommonClassQ_read F K R read hParity q hq] at h
  simp only [Bool.not_not,smul_smul] at h
  simp only [actualCommonClassDeriv,LinearMap.smul_apply,LinearMap.add_apply,
    Module.End.mul_apply,map_smul,map_add]
  calc
    _ = (1/2:ℂ) • ((2:ℂ) • F.susy.deriv i j (R f p w)) := by
      rw [smul_smul]; norm_num
    _ = _ := by rw [←h]; module
#print axioms XuGap.actualCommonClassQ_read
#print axioms XuGap.actualCommonClassBar_read
#print axioms XuGap.actualCommonClassDeriv_read
end XuGap
