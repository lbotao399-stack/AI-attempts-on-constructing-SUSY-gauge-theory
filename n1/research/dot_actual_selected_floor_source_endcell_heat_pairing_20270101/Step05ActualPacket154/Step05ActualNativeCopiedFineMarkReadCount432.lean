import Step05ActualNativeCopiedFineMarkWord432
import OriginalActualNativeGroupedPathPrice851

/-! Literal projection of original signed descriptors onto original
stored-read list, and number of retained occurrence reads in the
external copied / one-hot inner word. Each original occurrence is
counted, so repeated axes or same e never collapse by set conversion. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
open XuGap.ActualReplicaParent851
variable {n:ℕ}[NeZero n]

theorem rawTopNativeDescriptorActualReadProjection432(x:Site n)(p:List Step):
    (rawTopNativePathDescriptors432 x p).map Prod.fst=actualRouteReads x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [rawTopNativePathDescriptors432,List.map_cons,actualRouteReads,ih]
    cases s <;>rfl

theorem rawTopNativeCopiedFineMarkLength432(L:ℕ)(e:Link n)(ds:List (RawTopNativePhysicalDescriptor432 n)):
    (rawTopNativeCopiedFineMarkDescriptors432 L e ds).length≤
      ds.countP (fun d=>decide (crosses L d.1.1 d.1.2))+
      ds.countP (fun d=>decide (d.1=e)):=by
  induction ds with
  | nil=>simp [rawTopNativeCopiedFineMarkDescriptors432]
  | cons d ds ih=>
    by_cases hC:crosses L d.1.1 d.1.2 <;>by_cases hE:d.1=e <;>
      simp [rawTopNativeCopiedFineMarkDescriptors432,rawTopNativeCopiedFineMarkKeep432,hC,hE,List.countP_cons] at ih ⊢ <;> omega

theorem rawTopNativeCopiedFineMarkReadLength432(L:ℕ)(e:Link n)(x:Site n)(p:List Step):
    (rawTopNativeCopiedFineMarkDescriptors432 L e (rawTopNativePathDescriptors432 x p)).length≤
      (actualRouteReads x p).countP (fun l=>decide (crosses L l.1 l.2))+
      (actualRouteReads x p).countP (fun l=>decide (l=e)):=by
  rw [←rawTopNativeDescriptorActualReadProjection432]
  simpa only [List.countP_map,Function.comp_def] using
    rawTopNativeCopiedFineMarkLength432 L e (rawTopNativePathDescriptors432 x p)

theorem rawTopNativeCopiedFineMarkBeforeL432(L:ℕ)(e:Link n)(x:Site n)(p:List Step)(C:ℕ)
    (hCross:(actualRouteReads x p).countP (fun l=>decide (crosses L l.1 l.2))≤C)
    (hHit:(actualRouteReads x p).countP (fun l=>decide (l=e))≤3):
    (rawTopNativeCopiedFineMarkDescriptors432 L e (rawTopNativePathDescriptors432 x p)).length≤C+3:=
  (rawTopNativeCopiedFineMarkReadLength432 L e x p).trans (Nat.add_le_add hCross hHit)


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeDescriptorActualReadProjection432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCopiedFineMarkReadLength432

#print axioms Step17Source.Occupied.Marked.rawTopNativeCopiedFineMarkBeforeL432
