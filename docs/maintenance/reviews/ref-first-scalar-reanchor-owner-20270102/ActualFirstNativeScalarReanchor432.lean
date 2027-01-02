import B7ActualOldNativeEllTail432
import OriginalActualNativePermPath948
import ActualFirstStationaryDirectUnitMetric432

/-! Exact original raw column type and canonical lift decoder.
Native candidate bindings, not strict elaboration. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def firstNativeReanchorRoot (p:RegisteredFace n)(u:ActualOldNativeEllColumn432):RegisteredFace n :=
  actualOldNativeEllColumnTarget432 p u

def firstNativeReanchorColumn (u v:ActualOldNativeEllColumn432):ActualOldNativeEllColumn432 :=
  (fun j=>v.1 j-u.1 j,v.2)

/-- Uses exactly the RAW column decoder at each position, not a
new shortest representative. -/
theorem firstNativeReanchorSameLift (u v:ActualOldNativeEllColumn432):
    SameLift (actualOldNativeEllColumnPath432 u++
      actualOldNativeEllColumnPath432 (firstNativeReanchorColumn u v))
      (actualOldNativeEllColumnPath432 v) := by
  unfold actualOldNativeEllColumnPath432 firstNativeReanchorColumn
  convert actualCanonicalProductSameLift u.1 (fun j=>v.1 j-u.1 j) using 1
  funext j
  ring

def firstNativeJclPairRead (p:RegisteredFace n)(q:ActualOldNativeEllColumn432):Finset (Link n):=
  actualOldNativeEllFaceRead432 p ∪
    (actualRouteReads p.1 (actualOldNativeEllColumnPath432 q)).toFinset ∪
    actualOldNativeEllFaceRead432 (actualOldNativeEllColumnTarget432 p q)

/-- The original left endpoint face is already in both read
rosters. Thus the shared-support incidence does not require
numerical nonzero or a new graph merger. Any common signed
storage image of this face is still in the common read. -/
theorem firstNativeReanchorCommonFaceRead (p:RegisteredFace n)
    (u v:ActualOldNativeEllColumn432)(t rsel:ℝ):
    actualOldNativeEllFaceRead432 (firstNativeReanchorRoot p u) ⊆
      actualOldNativeEllPairRead432 t rsel p u v ∩
        firstNativeJclPairRead (firstNativeReanchorRoot p u) (firstNativeReanchorColumn u v):=by
  intro e he
  simp only [Finset.mem_inter]
  constructor
  · unfold actualOldNativeEllPairRead432
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ he))
  · unfold firstNativeJclPairRead
    exact Finset.mem_union_left _ (Finset.mem_union_left _ he)

/-- Literal existing actual canonical path edit program on the
two raw columns. The price is the sum of TRUE swept face
chords, not an assumed everywhere-weak configuration. -/
def firstNativeLocalReanchorChain (u v:ActualOldNativeEllColumn432):
    Chain ((actualOldNativeEllColumnPath432 u++
      actualOldNativeEllColumnPath432 (firstNativeReanchorColumn u v))++
      padding (actualOldNativeEllColumnPath432 v))
    (actualOldNativeEllColumnPath432 v++
      padding (actualOldNativeEllColumnPath432 u++
        actualOldNativeEllColumnPath432 (firstNativeReanchorColumn u v))) :=
  Classical.choose (perm_chain_count _ _ (padding_perm _ _ (firstNativeReanchorSameLift u v)))

theorem firstNativeLocalReanchorChord (U:Config n)(x:Site n)
    (u v:ActualOldNativeEllColumn432):
    XuGap.ActualNativeNonabelianPathStokes948.chord (signedTransport U x (actualOldNativeEllColumnPath432 u++
      actualOldNativeEllColumnPath432 (firstNativeReanchorColumn u v)))
      (signedTransport U x (actualOldNativeEllColumnPath432 v)) ≤
    chainPrice U x (firstNativeLocalReanchorChain u v):=by
  have h:=chainChord U x (firstNativeLocalReanchorChain u v)
  rw [pad_transport,pad_transport] at h
  exact h

end Step17Source.Occupied.Marked.OlderReferenceFirst
