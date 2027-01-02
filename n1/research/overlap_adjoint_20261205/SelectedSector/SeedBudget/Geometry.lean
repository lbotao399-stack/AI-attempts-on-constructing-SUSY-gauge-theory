import SeedBudget.Span

/-! The generated owner geometry is built on the original tree slice. Each channel keeps its physical row anchors and weight. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open AxialCopies (bad incident cell center)
open PatchGap (Plaquette)
open PhysicalWindows (liveLinks)
open NativeSchwartz
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}
open ActualGeneratedComponentIntegrated851 ActualEnergyOccurrence851 ActualSelectedEnergyRoster851
open ActualGeneratedMandatorySplit851
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
variable {F B C K A H : Type} [Fintype H]

structure Anchors (m : ℕ) (F B C K A H : Type) where
  fine : H → F → ActualNativeFaceSelectorBall851.Site m
  noise : H → B → ActualNativeFaceSelectorBall851.Site m
  coarse : H → C → ActualNativeFaceSelectorBall851.Site m
  compl : H → K → ActualNativeFaceSelectorBall851.Site m
  affine : H → A → ActualNativeFaceSelectorBall851.Site m
  selected : H → A → Bool
  w : H → ℝ

def regular (l : ℕ) [NeZero l] (V : Config m) (δ : ℝ) (fine : Finset (Plaquette (l*m)))
    (block : Finset (Link m)) (tree : Finset (Link (l*m))) (r : ℝ) :=
  liveLinks l m (center l) (TreeSlice.locations l V δ fine block) tree r

def geometry (l : ℕ) [NeZero l] (V : Config m) (δ : ℝ) (fine : Finset (Plaquette (l*m)))
    (block : Finset (Link m)) (tree : Finset (Link (l*m))) (r : ℝ) (d : Anchors m F B C K A H) :
    ActualOwnerGeometry (Y := ActualNativeFaceSelectorBall851.Site m)
      (Seed := Seeds l V δ fine block) (F := F) (B := B) (C := C) (K := K) (A := A)
      (H := H) (Fr := Link (l*m)) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)) where
  sites := sites l V δ fine block
  r := r
  fine := d.fine
  noise := d.noise
  coarse := d.coarse
  compl := d.compl
  affine := d.affine
  w := d.w
  selected := d.selected
  frozen := PhysicalWindows.frozen l m (center l) (TreeSlice.locations l V δ fine block) tree r
  fsite := projected l m (center l)
  anchorsDe := endpoints l m (center l)
  anchorsTag := locations
  anchorsPr := stencils l m (regular l V δ fine block tree r)
  kindPr := kind

structure Choices where
  j : ℝ
  D : ℝ
  lower : ℝ
  upper : ℝ
  outer : ℝ
  decay : ℝ
  reserve : ℝ
  haar : 0 < j
  spectral : 0 < lower
  outer_nn : 0 ≤ outer
  decay_pos : 0 < decay
  reserve_pos : 0 < reserve

def allowance (s : Choices) (J T : Type) [Fintype J] [Fintype T] :=
  max (Real.log (max 1 (deficit s.j s.D))) (max (3*(Real.log s.upper - Real.log s.lower)/2)
    (Real.log (max 1 ((max (Fintype.card J) (Fintype.card T):ℕ):ℝ))))

def rates (l : ℕ) (s : Choices) (J T : Type) [Fintype J] [Fintype T] : Rates where
  anchors := 4
  frozen := l^4*4
  paired := l^4*4 + l^4*4
  tags := 9
  ancillary := allowance s J T
  outer := s.outer
  decay := s.decay
  reserve := s.reserve
  ancillary_nn := le_max_of_le_left (Real.log_nonneg (le_max_left _ _))
  outer_nn := s.outer_nn
  decay_pos := s.decay_pos
  reserve_pos := s.reserve_pos

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.Anchors
#print axioms XuGap.SeedBudget.regular
#print axioms XuGap.SeedBudget.geometry
#print axioms XuGap.SeedBudget.Choices
#print axioms XuGap.SeedBudget.allowance
#print axioms XuGap.SeedBudget.rates
