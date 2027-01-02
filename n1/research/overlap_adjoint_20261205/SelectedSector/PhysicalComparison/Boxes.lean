import PhysicalComparison.Slots

/-! Physical comparison uses all positive bonds and all sorted plaquettes of both tori. The reverse reuse count depends on J alone. For short periods the multiplicity bound is uniform in the volume and the block side. -/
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
variable (J : ℕ) (hl : 0 < l) (odd : l = 2*(l/2)+1)
    {W : ℕ} (wide : 2*((J+3)*l)+1+2*l ≤ W*(l*m))
    {α : ℝ} (ha : 0 ≤ α) (region : Finset (Plaquette m))
    (hp : ∀ c ∈ region, localPrice J hl U V Q α c)
open SeedEnergy (capacity size)
open SeedReserves (rf rn rc)
local notation "X" => native D U V Q
local notation "fineBase" => finePos (l:=l) (m:=m)

def registered (odd : l = 2*(l/2)+1) (wide : 2*((J+3)*l)+1+2*l ≤ W*(l*m))
    (ha : 0 ≤ α) (hp : ∀ c ∈ region, localPrice J hl U V Q α c) :
    SeedEnergy.ComparisonRows X fineBase coarsePos bondPos region (J+10) (α*(W:ℝ)^4) 4 :=
  rows X fineBase coarsePos bondPos (roster D U V Q) J hl region odd wide ha hp

def boxes (odd : l = 2*(l/2)+1) (wide : 2*((J+3)*l)+1+2*l ≤ W*(l*m))
    (ha : 0 ≤ α) (hp : ∀ c ∈ region, localPrice J hl U V Q α c) :
    SeedReserves.Boxes X region (size (l^4*6) 4 (J+10) (α*(W:ℝ)^4) 4)
      (capacity 6 (J+10)) :=
  SeedEnergy.boxes X fineBase coarsePos bondPos fine_slots bond_slots coarse_slots
    (registered D U V Q J hl region odd wide ha hp)

omit [NeZero l] in
include hl in
theorem all_periods : 2*((J+3)*l)+1+2*l ≤ (2*J+9)*(l*m) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  calc
    _ ≤ 2*((J+3)*l)+l+2*l := by omega
    _ = (2*J+9)*(l*1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.registered
#print axioms XuGap.PhysicalComparison.boxes
#print axioms XuGap.PhysicalComparison.all_periods
