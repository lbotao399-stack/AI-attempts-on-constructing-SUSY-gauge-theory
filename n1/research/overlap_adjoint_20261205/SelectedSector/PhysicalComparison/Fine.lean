import PhysicalComparison.Window

/-! Charge the complete lifted fine sum to the registered physical rows. The multiplicity is one for fitting boxes and at most the fourth power of the period count otherwise. -/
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

theorem window_nn {Y : Type} [PseudoMetricSpace Y] {α : ℝ} (h : 0 ≤ α) (D : ℕ) (x y : Y) :
    0 ≤ window D α x y := by
  unfold window
  split
  · exact h
  exact le_rfl

omit [Fintype B] in
theorem fine (odd : l = 2*(l/2)+1) (c : C) {W : ℕ} (h : width ≤ W*(l*m)) :
    curvature r (root (labels.labels.output c).1) U width ≤
      (W:ℝ)^4 * ∑ i, window (J+10) 1 (g c) (f i) * rf X i := by
  let v := fun i => window (J+10) 1 (g c) (f i) * rf X i
  have hv (i) : 0 ≤ v i := mul_nonneg (window_nn zero_le_one _ _ _) (Real.sqrt_nonneg _)
  refine (bound r _ h U (v ∘ Function.surjInv labels.inputs) (fun _ => hv _)
    (fun s => register X f g b labels J hl odd c s)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (JointBox.inject _ (Function.injective_surjInv labels.inputs) v hv) (by positivity)

omit [Fintype B] in
theorem scaled (odd : l = 2*(l/2)+1) (c : C) {W : ℕ} (h : width ≤ W*(l*m))
    {α : ℝ} (ha : 0 ≤ α) :
    α * curvature r (root (labels.labels.output c).1) U width ≤
      ∑ i, window (J+10) (α*(W:ℝ)^4) (g c) (f i) * rf X i := by
  refine (mul_le_mul_of_nonneg_left (fine X f g b labels J hl odd c h) ha).trans (le_of_eq ?_)
  rw [← mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold window
  split <;> simp [mul_assoc]

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.window_nn
#print axioms XuGap.PhysicalComparison.fine
#print axioms XuGap.PhysicalComparison.scaled
