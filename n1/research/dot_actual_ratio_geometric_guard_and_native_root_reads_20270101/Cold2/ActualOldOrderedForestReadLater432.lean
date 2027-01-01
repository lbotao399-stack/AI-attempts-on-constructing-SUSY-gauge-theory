import ActualOldNativeCenteredForestCore432
import OriginalActualNativeGroupedPathPrice851

/-! Actual native signed stored-link reads of the literal centered
axis forest. Along a coordinate segment every other coordinate is
unchanged, even for reversed stored predecessor reads. The ordered
route consequence is used to exclude both opposite early-axis edges
from a plaquette's actual internal cell tree. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeGroupedPathPrice851
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldRouteStepAxis432:Step→Fin 4
  | .inl i=>i
  | .inr i=>i

theorem actualOldReplicatedRouteReadAxis432 (s:Step)(k:ℕ)(x:Site n)(e:Link n)
    (he:e∈actualRouteReads x (List.replicate k s)):
    e.2=actualOldRouteStepAxis432 s ∧
      ∀j:Fin 4,j≠actualOldRouteStepAxis432 s→
        actualOldNativeCoord432 e.1 j=actualOldNativeCoord432 x j:=by
  induction k generalizing x with
  | zero=>simp [actualRouteReads] at he
  | succ k ih=>
    simp only [List.replicate_succ,actualRouteReads,List.mem_cons] at he
    rcases he with h0|hr
    · subst e
      cases s with
      | inl i=>simp [stepStoredLink,actualOldRouteStepAxis432]
      | inr i=>
        refine ⟨rfl,?_⟩
        intro j hj
        change actualOldNativeCoord432 (retreat x i) j=_
        rw [actualOldNativeCoordRetreat432]
        simp [actualOldRouteStepAxis432,Ne.symm hj]
    · obtain ⟨ha,hc⟩:=ih (stepEnd x s) hr
      refine ⟨ha,?_⟩
      intro j hj
      rw [hc j hj]
      cases s with
      | inl i=>
        change actualOldNativeCoord432 (advance x i) j=_
        rw [actualOldNativeCoordAdvance432]
        simp [actualOldRouteStepAxis432,Ne.symm hj]
      | inr i=>
        change actualOldNativeCoord432 (retreat x i) j=_
        rw [actualOldNativeCoordRetreat432]
        simp [actualOldRouteStepAxis432,Ne.symm hj]

theorem actualOldAxisRouteReadAxis432(i:Fin 4)(z:ℤ)(x:Site n)(e:Link n)
    (he:e∈actualRouteReads x (axisRoute i z)):
    e.2=i ∧ ∀j:Fin 4,j≠i→
      actualOldNativeCoord432 e.1 j=actualOldNativeCoord432 x j:=by
  unfold axisRoute at he
  by_cases hz:z<0
  · simp only [hz,if_true] at he
    simpa [actualOldRouteStepAxis432] using
      actualOldReplicatedRouteReadAxis432 (.inr i) z.natAbs x e he
  · simp only [hz,if_false] at he
    simpa [actualOldRouteStepAxis432] using
      actualOldReplicatedRouteReadAxis432 (.inl i) z.natAbs x e he

/-- Actual concatenation of the literal axis routes, used only for
the fixed four entries of actualOrderedLiftRoute. -/
def actualOldAxisChain432(z:LiftVector):List(Fin 4)→List Step
  | []=>[]
  | j::js=>axisRoute j (z j)++actualOldAxisChain432 z js

theorem actualOldAxisChainReadLater432 (σ:FrameOrder)(z:LiftVector)
    (axes:List(Fin 4))
    (hordered:axes.Pairwise(fun i j=>σ.symm i<σ.symm j))
    (x:Site n)(e:Link n)(he:e∈actualRouteReads x (actualOldAxisChain432 z axes)):
    e.2∈axes ∧ ∀j:Fin 4,σ.symm e.2<σ.symm j→
      actualOldNativeCoord432 e.1 j=actualOldNativeCoord432 x j:=by
  induction axes generalizing x with
  | nil=>simp [actualOldAxisChain432,actualRouteReads] at he
  | cons i axes ih=>
    rw [actualOldAxisChain432,routeReads_append,List.mem_append] at he
    rw [List.pairwise_cons] at hordered
    rcases he with he|he
    · obtain ⟨hea,hec⟩:=actualOldAxisRouteReadAxis432 i (z i) x e he
      refine ⟨by simp [hea],?_⟩
      intro j hj
      have hji:j≠i:=by
        intro hji;subst j;rw [hea] at hj;exact (lt_irrefl _) hj
      exact hec j hji
    · obtain ⟨hem,hec⟩:=ih hordered.2 (endSigned x (axisRoute i (z i))) he
      refine ⟨List.mem_cons_of_mem _ hem,?_⟩
      intro j hj
      have hfirst:=hordered.1 e.2 hem
      have hne:i≠j:=by
        intro hh;subst j;exact (lt_asymm hfirst hj)
      rw [hec j hj,actualOldNativeCoordEndSigned432,axisRoute_net]
      simp [hne]

theorem actualOldOrderedForestReadLater432(σ:FrameOrder)(z:LiftVector)(x:Site n)(e:Link n)
    (he:e∈actualRouteReads x (actualOrderedLiftRoute σ z))
    (j:Fin 4)(hj:σ.symm e.2<σ.symm j):
    actualOldNativeCoord432 e.1 j=actualOldNativeCoord432 x j:=by
  let axes:List(Fin 4):=[σ 0,σ 1,σ 2,σ 3]
  have h:axes.Pairwise(fun i j=>σ.symm i<σ.symm j):=by
    simp [axes,List.pairwise_cons]
  have he':e∈actualRouteReads x (actualOldAxisChain432 z axes):=by
    simpa [axes,actualOldAxisChain432,actualOrderedLiftRoute,List.append_assoc] using he
  exact (actualOldAxisChainReadLater432 σ z axes h x e he').2 j hj

/-- Two opposite positive stored edges on the early axis cannot
both be read by axis-ordered routes with the same actual root and
tag. The two endpoints differ in the later coordinate (period>1).
This theorem allows two distinct target routes. -/
theorem actualOldOppositeForestEdgesNotBoth432
    (σ:FrameOrder)(z z':LiftVector)(root x:Site n)(i j:Fin 4)
    (hij:σ.symm i<σ.symm j)(hn:1<n)
    (he:(x,i)∈actualRouteReads root (actualOrderedLiftRoute σ z))
    (he':(advance x j,i)∈actualRouteReads root (actualOrderedLiftRoute σ z')):False:=by
  have h1:=actualOldOrderedForestReadLater432 σ z root (x,i) he j hij
  have h2:=actualOldOrderedForestReadLater432 σ z' root (advance x j,i) he' j hij
  change actualOldNativeCoord432 x j=actualOldNativeCoord432 root j at h1
  change actualOldNativeCoord432 (advance x j) j=actualOldNativeCoord432 root j at h2
  rw [actualOldNativeCoordAdvance432] at h2
  simp only [if_true] at h2
  rw [←h1] at h2
  have hz:(1:ZMod n)=0:=add_left_cancel (by simpa using h2)
  have hv:=congrArg ZMod.val hz
  simpa [ZMod.val_one, Nat.mod_eq_of_lt hn] using hv

end
end Step17Source.Occupied.Marked
