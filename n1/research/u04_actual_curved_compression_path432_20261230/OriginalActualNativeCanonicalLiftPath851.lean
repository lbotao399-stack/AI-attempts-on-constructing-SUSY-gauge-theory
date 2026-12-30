import OriginalActualNativePermPath948
import Mathlib.Tactic

/-! The actual canonical ordered coordinate route of a lifted integer
vector. Its same-lift property for concatenation is generated from
literal signed integer counts, not an assumed sorting witness. -/
namespace XuGap.ActualNativeCanonicalLiftPath851
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
open scoped BigOperators
local instance : BEq Step := instBEqOfDecidableEq

abbrev LiftVector:=Fin 4→ℤ

def axisRoute (j:Fin 4)(z:ℤ):List Step:=
  List.replicate z.natAbs (if z<0 then Sum.inr j else Sum.inl j)

def canonicalRoute (z:LiftVector):List Step:=
  axisRoute 0 (z 0)++axisRoute 1 (z 1)++axisRoute 2 (z 2)++axisRoute 3 (z 3)

def signedNet (p:List Step)(j:Fin 4):ℤ:=(p.count (.inl j):ℤ)-(p.count (.inr j):ℤ)

theorem stepCount_replicate (s t:Step)(n:ℕ):
    (List.replicate n t).count s=if t=s then n else 0:=by
  rw [List.count_replicate]
  simp [beq_iff_eq]

theorem axisRoute_net (i j:Fin 4)(z:ℤ):signedNet (axisRoute i z) j=if i=j then z else 0:=by
  by_cases h:i=j
  · subst j
    by_cases hz:z<0
    · simp [axisRoute,signedNet,hz,stepCount_replicate,Int.ofNat_natAbs_of_nonpos hz.le]
    · simp [axisRoute,signedNet,hz,stepCount_replicate,Int.natAbs_of_nonneg (le_of_not_gt hz)]
  · by_cases hz:z<0
    · simp [axisRoute,signedNet,hz,stepCount_replicate,h]
    · simp [axisRoute,signedNet,hz,stepCount_replicate,h]

theorem signedNet_append (p q:List Step)(j:Fin 4):signedNet (p++q) j=signedNet p j+signedNet q j:=by
  unfold signedNet
  rw [List.count_append,List.count_append]
  push_cast
  ring

theorem canonicalRoute_net (z:LiftVector)(j:Fin 4):signedNet (canonicalRoute z) j=z j:=by
  simp only [canonicalRoute,signedNet_append,axisRoute_net]
  fin_cases j <;> simp

theorem canonicalRoute_length (z:LiftVector): (canonicalRoute z).length=∑i,(z i).natAbs:=by
  simp [canonicalRoute,axisRoute,Fin.sum_univ_four, Nat.add_assoc]

theorem actualCanonicalProductSameLift (z w:LiftVector):
    SameLift (canonicalRoute z++canonicalRoute w) (canonicalRoute (fun i=>z i+w i)):=by
  intro j
  have h : signedNet (canonicalRoute z++canonicalRoute w) j=
      signedNet (canonicalRoute (fun i=>z i+w i)) j:=by
    simp only [signedNet_append,canonicalRoute_net]
  unfold signedNet at h
  change (canonicalRoute z++canonicalRoute w).count (Sum.inl j:Step)+(canonicalRoute (fun i=>z i+w i)).count (Sum.inr j:Step)=
    (canonicalRoute (fun i=>z i+w i)).count (Sum.inl j:Step)+(canonicalRoute z++canonicalRoute w).count (Sum.inr j:Step)
  omega

end XuGap.ActualNativeCanonicalLiftPath851
#print axioms XuGap.ActualNativeCanonicalLiftPath851.axisRoute_net
#print axioms XuGap.ActualNativeCanonicalLiftPath851.canonicalRoute_net
#print axioms XuGap.ActualNativeCanonicalLiftPath851.canonicalRoute_length
#print axioms XuGap.ActualNativeCanonicalLiftPath851.actualCanonicalProductSameLift
