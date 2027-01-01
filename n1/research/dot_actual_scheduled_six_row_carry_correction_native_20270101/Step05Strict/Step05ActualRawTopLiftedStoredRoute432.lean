import Step05ActualRawTopHullCoords432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
variable {n:ℕ}[NeZero n]

theorem rawTopSiteCoordExt432(x y:Site n)(h:∀j:Fin 4,coord x j=coord y j):x=y:=by
  exact Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

def rawTopLiftedNext432(v:LiftVector)(s:Step):LiftVector:=
  fun μ=>v μ+signedNet [s] μ

theorem rawTopLiftedNextPhysical432(o:Site n)(v:LiftVector)(s:Step):
    actualRawTopHullSite432 o (rawTopLiftedNext432 v s)=
      stepEnd (actualRawTopHullSite432 o v) s:=by
  apply rawTopSiteCoordExt432
  intro μ
  apply (ZMod.finEquiv n).injective
  rw [rawTopHullCoord432,rawTopSignedCoordStep432,rawTopHullCoord432]
  unfold rawTopLiftedNext432
  push_cast
  ring

theorem rawTopLiftedHullZero432(o:Site n):actualRawTopHullSite432 o 0=o:=by
  apply rawTopSiteCoordExt432
  intro μ
  apply (ZMod.finEquiv n).injective
  rw [rawTopHullCoord432]
  simp

theorem rawTopLiftedPositiveUnit432(v:LiftVector)(i:Fin 4):
    rawTopLiftedNext432 v (.inl i)=v+actualRawTopLiftUnit432 i:=by
  funext μ
  by_cases h:i=μ <;> simp [rawTopLiftedNext432,actualRawTopLiftUnit432,signedNet,h]

theorem rawTopLiftedAdvance432(o:Site n)(v:LiftVector)(i:Fin 4):
    actualRawTopHullSite432 o (v+actualRawTopLiftUnit432 i)=
      advance (actualRawTopHullSite432 o v) i:=by
  rw [←rawTopLiftedPositiveUnit432,rawTopLiftedNextPhysical432]
  rfl

/-- Geometric lifted read base (reverse step uses its
predecessor) and actual stored positive axis. Retain path
repetition in the list. -/
abbrev RawTopLiftedStored432:=LiftVector×Fin 4

def rawTopLiftedStoredStep432(v:LiftVector):Step→RawTopLiftedStored432
  | .inl i=>(v,i)
  | .inr i=>(rawTopLiftedNext432 v (.inr i),i)

def rawTopPhysicalStoredStep432(x:Site n):Step→Link n
  | .inl i=>(x,i)
  | .inr i=>(retreat x i,i)

def rawTopLiftedStoredPath432:LiftVector→List Step→List RawTopLiftedStored432
  | _,[]=>[]
  | v,s::p=>rawTopLiftedStoredStep432 v s::
      rawTopLiftedStoredPath432 (rawTopLiftedNext432 v s) p

def rawTopPhysicalStoredPath432:Site n→List Step→List (Link n)
  | _,[]=>[]
  | x,s::p=>rawTopPhysicalStoredStep432 x s::
      rawTopPhysicalStoredPath432 (stepEnd x s) p

def rawTopStoredPhysical432(o:Site n)(v:RawTopLiftedStored432):Link n:=
  (actualRawTopHullSite432 o v.1,v.2)

theorem rawTopStoredStepPhysical432(o:Site n)(v:LiftVector)(s:Step):
    rawTopStoredPhysical432 o (rawTopLiftedStoredStep432 v s)=
      rawTopPhysicalStoredStep432 (actualRawTopHullSite432 o v) s:=by
  cases s <;> simp [rawTopStoredPhysical432,rawTopLiftedStoredStep432,
    rawTopPhysicalStoredStep432,rawTopLiftedNextPhysical432,stepEnd]

theorem rawTopStoredPathPhysical432(o:Site n)(v:LiftVector)(p:List Step):
    (rawTopLiftedStoredPath432 v p).map (rawTopStoredPhysical432 o)=
      rawTopPhysicalStoredPath432 (actualRawTopHullSite432 o v) p:=by
  induction p generalizing v with
  | nil=>rfl
  | cons s p ih=>
    simp [rawTopLiftedStoredPath432,rawTopPhysicalStoredPath432,
      rawTopStoredStepPhysical432,ih,rawTopLiftedNextPhysical432]

/-- Actual full lifted read roster from any original declared
complete read set, with both endpoints contained in the
same chosen rectangle. The true native end and injectivity
are consequences, no free local path map. -/
def rawTopLiftedReadsFromRoster432(o:Site n)(H:Finset LiftVector)
    (E:Finset RawTopLiftedStored432)
    (h0:(0:LiftVector)∈H)
    (hWidth:∀v∈H,∀w∈H,∀j:Fin 4, |v j-w j|<(n:ℤ))
    (hCover:∀e∈E,e.1∈H ∧ e.1+actualRawTopLiftUnit432 e.2∈H):
    ActualRawTopLiftedReads432 o H (E.image (rawTopStoredPhysical432 o)) where
  inj:=rawTopLiftedHullInject432 o H hWidth
  zeroMem:=h0
  zeroEnd:=rawTopLiftedHullZero432 o
  base:=by
    intro e he
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp he
    exact ⟨v.1,(hCover v hv).1,(hCover v hv).2,rfl,rawTopLiftedAdvance432 o v.1 v.2⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopLiftedNextPhysical432
#print axioms Step17Source.Occupied.Marked.rawTopStoredPathPhysical432
#print axioms Step17Source.Occupied.Marked.rawTopLiftedReadsFromRoster432
