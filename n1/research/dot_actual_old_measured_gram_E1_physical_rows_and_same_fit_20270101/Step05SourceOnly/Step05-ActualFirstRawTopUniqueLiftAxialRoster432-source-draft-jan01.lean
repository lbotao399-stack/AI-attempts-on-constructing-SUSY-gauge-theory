import Step05ActualFirstRawTopAxialLinkPolyRoster432
import OriginalActualNativeCanonicalLiftPath851

/-! Deterministic common-lift node route for the original
short raw F hull. A true injective rectangle and complete
lifted read roster must supply actual lift membership and
one-step endpoint positions; no torus shortest route or
field-dependent path choice. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
variable {n:ℕ}[NeZero n]

def actualRawTopHullSite432(origin:Site n)(v:LiftVector):Site n:=
  endSigned origin (canonicalRoute v)

def actualRawTopHullLift432(origin:Site n)(H:Finset LiftVector)(x:Site n):LiftVector:=by
  classical
  exact if h:∃v∈H,actualRawTopHullSite432 origin v=x then Classical.choose h
    else 0

theorem actualRawTopHullLiftExact432(origin:Site n)(H:Finset LiftVector)
    (hInject:∀v∈H,∀w∈H,actualRawTopHullSite432 origin v=actualRawTopHullSite432 origin w→v=w)
    (v:LiftVector)(hv:v∈H):
    actualRawTopHullLift432 origin H (actualRawTopHullSite432 origin v)=v:=by
  classical
  unfold actualRawTopHullLift432
  have h:∃w∈H,actualRawTopHullSite432 origin w=actualRawTopHullSite432 origin v:=⟨v,hv,rfl⟩
  rw [dif_pos h]
  exact hInject _ (Classical.choose_spec h).1 v hv (Classical.choose_spec h).2

def actualRawTopLiftUnit432(i:Fin 4):LiftVector:=fun j=>if i=j then 1 else 0

theorem actualRawTopCanonicalAdjacentLift432(v:LiftVector)(i:Fin 4):
    SameLift (canonicalRoute v++[.inl i])
      (canonicalRoute (v+actualRawTopLiftUnit432 i)):=by
  intro j
  have h:=signedNet_append (canonicalRoute v) [.inl i] j
  rw [canonicalRoute_net] at h
  have h':signedNet (canonicalRoute (v+actualRawTopLiftUnit432 i)) j=
      v j+actualRawTopLiftUnit432 i j:=by simp [canonicalRoute_net]
  have hs:signedNet ([.inl i]:List Step) j=actualRawTopLiftUnit432 i j:=by
    by_cases hh:i=j <;> simp [signedNet,actualRawTopLiftUnit432,hh]
  rw [hs] at h
  unfold signedNet at h h'
  omega

/-- Each actual stored read has a literal lifted base and
its one positive-axis successor inside the same original
chosen rectangle. No numerical gauge field dependence. -/
structure ActualRawTopLiftedReads432(origin:Site n)(H:Finset LiftVector)
    (reads:Finset(Link n)) where
  inj:∀v∈H,∀w∈H,actualRawTopHullSite432 origin v=actualRawTopHullSite432 origin w→v=w
  zeroMem:(0:LiftVector)∈H
  zeroEnd:actualRawTopHullSite432 origin 0=origin
  base:∀e∈reads,∃v∈H, v+actualRawTopLiftUnit432 e.2∈H ∧
    actualRawTopHullSite432 origin v=e.1 ∧
    actualRawTopHullSite432 origin (v+actualRawTopLiftUnit432 e.2)=advance e.1 e.2

def actualRawTopAxialFromHull432(origin:Site n)(H:Finset LiftVector)
    (reads:Finset(Link n))(A:ActualRawTopLiftedReads432 origin H reads):
    ActualRawTopAxialReadRoster432 origin reads where
  nodeRoute x:=canonicalRoute (actualRawTopHullLift432 origin H x)
  rootRoute:=by
    have h:=actualRawTopHullLiftExact432 origin H A.inj 0 A.zeroMem
    rw [A.zeroEnd] at h
    rw [h]
    simp [canonicalRoute,axisRoute]
  baseEnd:=by
    intro e he
    obtain ⟨v,hv,hw,hbase,hend⟩:=A.base e he
    have r:=actualRawTopHullLiftExact432 origin H A.inj v hv
    rw [hbase] at r
    rw [r]
    exact hbase
  endEnd:=by
    intro e he
    obtain ⟨v,hv,hw,hbase,hend⟩:=A.base e he
    have r:=actualRawTopHullLiftExact432 origin H A.inj _ hw
    rw [hend] at r
    rw [r]
    exact hend
  sameLift:=by
    intro e he
    obtain ⟨v,hv,hw,hbase,hend⟩:=A.base e he
    have r:=actualRawTopHullLiftExact432 origin H A.inj v hv
    have s:=actualRawTopHullLiftExact432 origin H A.inj _ hw
    rw [hbase] at r
    rw [hend] at s
    rw [r,s]
    exact actualRawTopCanonicalAdjacentLift432 v e.2

end Step17Source.Occupied.Marked
