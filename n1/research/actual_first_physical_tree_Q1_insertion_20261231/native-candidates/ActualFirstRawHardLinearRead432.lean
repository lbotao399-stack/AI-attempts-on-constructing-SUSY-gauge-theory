import ActualFirstRawHardSiteCore432
import ActualFirstHardMidLinearGradient432
import ActualFirstNativeLinearPathEditGap432

/-! Exact physical hard fine cochain reindex into the original
native signed path calculus. Same stored positive link, negative
predecessor and raw fine physical cutoff coordinates. This is the
actual linear-row bridge for the first full tree gap. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeSignedPathStokes948
variable {N:ℕ+}

/-- The physical A color read in the original native hard fine
stored-coordinate chart, with no extra MID translation. -/
def actualFirstRawHardNativeCochain432 (cutHard:Paper.Lattice (N*2))
    (A:ActualPhysicalFlatPotential432 (N*2))(c:Fin 3):Cochain (N*2).val:=
  fun e=>A ((siteEquiv (N*2) cutHard e.1,e.2),c)

def actualPhysicalLinearStepRead432 {K:ℕ+}(A:ActualPhysicalFlatPotential432 K)
    (c:Fin 3)(x:Paper.Lattice K)(s:Step):ℝ:=
  match s with
  | .inl _=>A (actualOccupiedPaperPositiveRead x s,c)
  | .inr _=> -A (actualOccupiedPaperPositiveRead x s,c)

def actualPhysicalLinearPathRead432 {K:ℕ+}(A:ActualPhysicalFlatPotential432 K)
    (c:Fin 3)(x:Paper.Lattice K):List Step→ℝ
  | []=>0
  | s::p=>actualPhysicalLinearStepRead432 A c x s+
    actualPhysicalLinearPathRead432 A c (actualOccupiedPaperEnd x s) p

/-- Exact negative-direction predecessor and coefficient sign. -/
theorem actualFirstRawHardNativeStep432 (cutHard:Paper.Lattice (N*2))
    (A:ActualPhysicalFlatPotential432 (N*2))(c:Fin 3)
    (x:Site (N*2).val)(s:Step):
    stepVal (actualFirstRawHardNativeCochain432 cutHard A c) x s=
      actualPhysicalLinearStepRead432 A c (siteEquiv (N*2) cutHard x) s:=by
  rcases s with j|j
  · rfl
  · have h:siteEquiv (N*2) cutHard (retreat x j)=
        siteEquiv (N*2) cutHard x-Paper.unitStep j:=
      actualFirstRawHardSite_step432 cutHard x (.inr j)
    simp [stepVal,actualFirstRawHardNativeCochain432,actualPhysicalLinearStepRead432,
      actualOccupiedPaperPositiveRead,h]

/-- Physical raw fine path read equals native sumSigned at the
exact actual start. Thus native edit anchors and the physical
linear stationary tree row are the same true links. -/
theorem actualFirstRawHardNativePath432 (cutHard:Paper.Lattice (N*2))
    (A:ActualPhysicalFlatPotential432 (N*2))(c:Fin 3)
    (x:Site (N*2).val)(p:List Step):
    sumSigned (actualFirstRawHardNativeCochain432 cutHard A c) x p=
      actualPhysicalLinearPathRead432 A c (siteEquiv (N*2) cutHard x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [sumSigned,actualPhysicalLinearPathRead432,actualFirstRawHardNativeStep432]
    rw [ih,actualFirstRawHardSite_step432]

/-- One actual physical oriented face circulation in the linear
raw hard fine potential. Positive order i,j fixed by caller's
actual face orientation. -/
def actualPhysicalLinearFace432 {K:ℕ+}(A:ActualPhysicalFlatPotential432 K)
    (c:Fin 3)(x:Paper.Lattice K)(i j:Fin 4):ℝ:=
  actualPhysicalLinearPathRead432 A c x [.inl i,.inl j,.inr i,.inr j]

/-- The actual native positive curl at a stored base is exactly the
actual raw hard fine physical four-link linear face. No color or
hard-ratio multiplier. -/
theorem actualFirstRawHardNativeCurl432 (cutHard:Paper.Lattice (N*2))
    (A:ActualPhysicalFlatPotential432 (N*2))(c:Fin 3)
    (x:Site (N*2).val)(i j:Fin 4):
    curl (actualFirstRawHardNativeCochain432 cutHard A c) x i j=
      actualPhysicalLinearFace432 A c (siteEquiv (N*2) cutHard x) i j:=by
  unfold actualPhysicalLinearFace432
  rw [←actualFirstRawHardNativePath432]
  simp only [curl,sumSigned,stepVal,stepEnd]
  have h:retreat (advance (advance x i) j) i=advance x j:=by
    rw [←advance_retreat_comm (advance x i) i j,retreat_advance]
  simp only [h,retreat_advance] <;> ring

/-- A path all of whose *actual* physical positive stored read
entries vanish has exactly zero stationary linear integral. No
numerical support filtering and no endpoint sign assumption. -/
theorem actualPhysicalLinearPathZero432 {K:ℕ+}(A:ActualPhysicalFlatPotential432 K)
    (c:Fin 3)(x:Paper.Lattice K)(p:List Step)
    (hz:∀e∈actualOccupiedPaperReadList x p,A (e,c)=0):
    actualPhysicalLinearPathRead432 A c x p=0:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have hh:A (actualOccupiedPaperPositiveRead x s,c)=0:=
      hz _ (by simp [actualOccupiedPaperReadList])
    have ht:∀e∈actualOccupiedPaperReadList (actualOccupiedPaperEnd x s) p,A (e,c)=0:=by
      intro e he
      exact hz e (by simp only [actualOccupiedPaperReadList,List.mem_cons];exact Or.inr he)
    rw [actualPhysicalLinearPathRead432,ih _ ht]
    cases s <;> simp [actualPhysicalLinearStepRead432,hh]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawHardNativePath432
#print axioms Step17Source.Occupied.Marked.actualFirstRawHardNativeCurl432
#print axioms Step17Source.Occupied.Marked.actualPhysicalLinearPathZero432
