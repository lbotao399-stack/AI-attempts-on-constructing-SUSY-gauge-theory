import PhysicalComparison.Radius

/-! Use one row representative per registered physical plaquette. The coarse and fine anchor allowances add five to the projected radius. -/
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

def window {Y : Type} [PseudoMetricSpace Y] (D : ℕ) (α : ℝ) (x y : Y) :=
  if dist x y ≤ (D:ℝ) then α else 0

omit [Fintype F] [Fintype B] in
theorem fine_near (odd : l = 2*(l/2)+1) (c : C) (s : Faces) (i : F)
    (he : labels.labels.item i = physical r (root (labels.labels.output c).1) s) :
    dist (g c) (f i) ≤ ((J+10:ℕ):ℝ) := by
  have a := radius J odd hl (labels.labels.output c).1 s.val.1
  have t := SeedBudget.corner_span (labels.labels.item i) _ (labels.labels.corner i)
  rw [he] at t
  have d := labels.labels.fine i
  rw [dist_comm] at d
  refine (dist_triangle _ _ _).trans ((add_le_add (labels.labels.coarse c)
    ((dist_triangle _ _ _).trans (add_le_add a
      ((dist_triangle _ _ _).trans (add_le_add t d))))).trans ?_)
  push_cast
  linarith

omit [Fintype F] [Fintype B] in
theorem register (odd : l = 2*(l/2)+1) (c : C) (s : Faces) :
    TreeSlice.curvature U (physical r (root (labels.labels.output c).1) s) ≤
      window (J+10) 1 (g c) (f (Function.surjInv labels.inputs
        (physical r (root (labels.labels.output c).1) s))) *
        rf X (Function.surjInv labels.inputs (physical r (root (labels.labels.output c).1) s)) := by
  rw [window,if_pos (fine_near X f g b labels J hl odd c s _
      (Function.surjInv_eq _ _)),one_mul,rf,labels.labels.face,Function.surjInv_eq labels.inputs]

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.window
#print axioms XuGap.PhysicalComparison.fine_near
#print axioms XuGap.PhysicalComparison.register
