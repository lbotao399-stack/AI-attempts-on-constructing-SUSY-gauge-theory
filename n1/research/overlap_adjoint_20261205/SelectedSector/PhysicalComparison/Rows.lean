import PhysicalComparison.Chart

/-! Produce the original comparison rows with numerical geometry on any supported region. The fine and noise coefficients carry separate prices. -/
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
open SeedReserves (rf rn rc)
variable {F B C K : Type} [Fintype F] [Fintype B]
    (X : Input (n := l*m) (m := m) (F := F) (B := B) (C := C) (K := K))
    (f : F → ActualNativeFaceSelectorBall851.Site m)
    (g : C → ActualNativeFaceSelectorBall851.Site m)
    (b : B → ActualNativeFaceSelectorBall851.Site m)
    {U : Config (l*m)} {V Q : Config m}
    (labels : SeedEnergy.Roster X f g b U V Q)
variable (J : ℕ) (hl : 0 < l)
local notation "r" => ((J+3)*l)
local notation "width" => (2*r+1+2*l)
local notation "Faces" => ActualOldRawPatchFace432 (lift r (p:=2*r+1+2*l))
local notation "root" => fineCenter l hl (n:=l*m) rfl
variable {W : ℕ} {α : ℝ}
    (odd : l = 2*(l/2)+1) (wide : 2*((J+3)*l)+1+2*l ≤ W*(l*m))
    (region : Finset C)

def rows (odd : l = 2*(l/2)+1) (wide : width ≤ W*(l*m)) (ha : 0 ≤ α)
    (hp : ∀ c ∈ region, localPrice J hl U V Q α (labels.labels.output c)) :
    SeedEnergy.ComparisonRows X f g b region (J+10) (α*(W:ℝ)^4) 4 where
  fine c i := window (J+10) (α*(W:ℝ)^4) (g c) (f i)
  noise c j := window (J+10) 4 (g c) (b j)
  finePos := by positivity
  noisePos := by norm_num
  positive _ _ := window_nn (by positivity) _ _ _
  nonneg _ _ := window_nn (by norm_num) _ _ _
  fineCap _ _ _ := window_le (by positivity) _ _ _
  noiseCap _ _ _ := window_le (by norm_num) _ _ _
  input _ _ _ := window_support
  bond _ _ _ := window_support
  chart c hc := chart X f g b labels J hl odd wide ha c (hp c hc)

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.rows
