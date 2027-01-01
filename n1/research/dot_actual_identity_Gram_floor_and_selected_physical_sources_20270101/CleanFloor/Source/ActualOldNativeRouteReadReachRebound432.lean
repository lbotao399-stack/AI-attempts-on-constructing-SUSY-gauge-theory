import ActualOldNativeInjectiveLocalLiftRebound432
import ActualProtectedRecordCompleteReadCoreRebound432

/-! Literal signed route read reach. Actual negative stored
predecessor and both positive endpoints are kept. No shortest
periodic route substitution. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldNativeReach432(x y:Site n)(B:ℕ):Prop:=
  ∃p:List Step,p.length≤B∧endSigned x p=y

theorem actualOldNativeReachMonotone432(x y:Site n)(B C:ℕ)
    (h:actualOldNativeReach432 x y B)(hle:B≤C):actualOldNativeReach432 x y C:=by
  obtain ⟨p,hp,he⟩:=h
  exact ⟨p,hp.trans hle,he⟩

theorem actualOldNativeReachTrans432(x y z:Site n)(B C:ℕ)
    (h:actualOldNativeReach432 x y B)(h':actualOldNativeReach432 y z C):
    actualOldNativeReach432 x z (B+C):=by
  obtain ⟨p,hp,he⟩:=h
  obtain ⟨q,hq,hf⟩:=h'
  refine ⟨p++q,by simpa using Nat.add_le_add hp hq,?_⟩
  rw [endSigned_append,he,hf]

theorem actualOldNativeReadEndpointsReach432(x:Site n)(p:List Step)(e:Link n)
    (he:e∈actualRouteReads x p):
    actualOldNativeReach432 x e.1 p.length∧
      actualOldNativeReach432 x (advance e.1 e.2) p.length:=by
  induction p generalizing x with
  | nil=>simp [actualRouteReads] at he
  | cons s p ih=>
    simp only [actualRouteReads,List.mem_cons] at he
    rcases he with he|he
    · subst e
      rcases s with j|j
      · refine ⟨⟨[],by simp, rfl⟩,⟨[Sum.inl j],by simp, rfl⟩⟩
      · refine ⟨⟨[Sum.inr j],by simp,rfl⟩,⟨[],by simp,?_⟩⟩
        simp [endSigned,stepStoredLink,advance_retreat]
    · have h:=ih (stepEnd x s) he
      have h0:actualOldNativeReach432 x (stepEnd x s) 1:=⟨[s],by simp,rfl⟩
      have h1:=actualOldNativeReachTrans432 x (stepEnd x s) e.1 1 p.length h0 h.1
      have h2:=actualOldNativeReachTrans432 x (stepEnd x s) (advance e.1 e.2) 1 p.length h0 h.2
      simpa [Nat.add_comm] using And.intro h1 h2

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeReadEndpointsReach432
