import PhysicalComparison.Rows

/-! Populate the original six-row input with the numerical fine field, coarse field, predictor, all sorted positive face indices, positive noise bonds and actual physical anchor metrics. The supplied thresholds and operator arrays are retained. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851 NativeSchwartz
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeCurvatureChord851 (chord)
open AxialSupply (Box site lift curvature)
open Step17Source.Occupied.Marked (ActualOldRawPatchFace432)
open PatchGap (Plaquette)
open AxialCopies (cell center)
open ActualRepairCompatiblePair851 (fineCenter)
open scoped Classical
variable {l m : ℕ} [NeZero l] [NeZero m]
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := SeedBudget.torus m
open ActualPhysicalRowPriceBinding851 (Input)
open ActualNativeFaceSelectorBall851 (faceDist)
open ActualNativeOwnerFineCount851 (fineAnchor)
variable {K : Type} (D : Input (n:=l*m) (m:=m)
    (F:=Plaquette (l*m)) (B:=Link m) (C:=Plaquette m) (K:=K))
    (U : Config (l*m)) (V Q : Config m)

def finePos (i : Plaquette (l*m)) := anchor (cell l m (center l) i.1)

def coarsePos (i : Plaquette m) := anchor i.1

def bondPos (e : Link m) := anchor e.1

def native : Input (n:=l*m) (m:=m)
    (F:=Plaquette (l*m)) (B:=Link m) (C:=Plaquette m) (K:=K) :=
  {D with
    U := U
    V := V
    fx := fun i => i.1
    fμ := fun i => i.2.1.1
    fν := fun i => i.2.1.2
    cx := fun i => i.1
    cμ := fun i => i.2.1.1
    cν := fun i => i.2.1.2
    bond := id
    Q := Q
    df := faceDist (fun i => anchor i.1)
    dc := faceDist (fun i => anchor i.1)}

def roster : SeedEnergy.Roster (native D U V Q) (finePos (l:=l) (m:=m)) coarsePos bondPos U V Q where
  labels := {
    item := id
    face := fun _ => chord_read _ _ _ _
    fine := fun _ => by
      change dist (finePos _) (finePos _) ≤ 1
      simp
    corner := fun i => by
      apply Finset.mem_image.mpr
      exact ⟨i.1,by simp [AxialCopies.incident],rfl⟩
    metric := fun _ _ => rfl
    output := id
    coarse := fun i => by simp [coarsePos]
    value := fun _ => chord_read _ _ _ _ }
  bond := id
  noise := fun _ => rfl
  position := fun e => by simp [bondPos]
  inputs := Function.surjective_id
  outputs := Function.surjective_id
  bonds := Function.surjective_id

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.finePos
#print axioms XuGap.PhysicalComparison.coarsePos
#print axioms XuGap.PhysicalComparison.bondPos
#print axioms XuGap.PhysicalComparison.native
#print axioms XuGap.PhysicalComparison.roster
