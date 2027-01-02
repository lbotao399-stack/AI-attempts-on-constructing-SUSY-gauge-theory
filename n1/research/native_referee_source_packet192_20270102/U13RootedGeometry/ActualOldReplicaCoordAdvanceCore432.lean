import OriginalActualNativeCenteredSiteCore851

/-! Literal coordAdvance from OriginalActualReplicaParent851, before
unrelated crossing and replica records. -/
namespace XuGap.ActualReplicaParent851
open ActualFiniteSU2OverlapU01
variable {n:ℕ}[NeZero n]
theorem coordAdvance (x:Site n)(j i:Fin 4):
    coord (advance x j) i=if j=i then coord x i+1 else coord x i:=by
  fin_cases j <;> fin_cases i <;> simp [coord,advance]
end XuGap.ActualReplicaParent851
#print axioms XuGap.ActualReplicaParent851.coordAdvance
