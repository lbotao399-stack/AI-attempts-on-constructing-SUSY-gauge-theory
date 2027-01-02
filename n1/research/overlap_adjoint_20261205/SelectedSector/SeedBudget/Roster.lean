import SeedBudget.Coverage

/-! At H300 retain even the query at a suppressed coverage site. At H304 include the broad chart and the regular Haar factor of the very same active link. -/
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

abbrev Profiles (l m : ℕ) (reg : Finset (Link (l*m))) :=
  Plaquette (l*m) ⊕ Link m ⊕ Site (l*m) ⊕ ↥reg ⊕ ↥reg

def kind {reg : Finset (Link (l*m))} : Profiles l m reg → OriginalShortMandatoryKind851
  | .inl _ => .finePlaquettePartition
  | .inr (.inl _) => .coarseNoisePartition
  | .inr (.inr (.inl _)) => .coverageTest
  | .inr (.inr (.inr (.inl _))) => .broadChart
  | .inr (.inr (.inr (.inr _))) => .regularHaarRatio

def stencils (l m : ℕ) [NeZero l] [NeZero m] (reg : Finset (Link (l*m))) :
    Profiles l m reg → Finset (ActualNativeFaceSelectorBall851.Site m)
  | .inl p => corners l m p
  | .inr (.inl b) => locations (.inr b)
  | .inr (.inr (.inl x)) => {anchor (cell l m (center l) x)}
  | .inr (.inr (.inr (.inl e))) => endpoints l m (center l) e.val
  | .inr (.inr (.inr (.inr e))) => endpoints l m (center l) e.val

local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m

theorem pair_span {Y : Type} [PseudoMetricSpace Y] [DecidableEq Y]
    (hr : 1 ≤ r) {a b : Y} (h : dist a b ≤ 1)
    (x : Y) (hx : x ∈ ({a,b} : Finset Y)) (y : Y) (hy : y ∈ ({a,b} : Finset Y)) :
    dist x y ≤ 8*r := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    first | (rw [dist_self]; linarith) | (linarith [dist_comm x y])

theorem key_span (hr : 1 ≤ r) (i : Site m ⊕ Link m) :
    ∀ x ∈ locations i, ∀ y ∈ locations i, dist x y ≤ 8*r := by
  cases i with
  | inl i =>
    simp only [locations,Finset.mem_singleton,forall_eq,dist_self]
    linarith
  | inr i =>
    apply pair_span hr
    change (nativeSupDist _ _ : ℝ) ≤ 1
    exact_mod_cast PatchGap.one_step i.1 i.2

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.Profiles
#print axioms XuGap.SeedBudget.kind
#print axioms XuGap.SeedBudget.stencils
#print axioms XuGap.SeedBudget.pair_span
#print axioms XuGap.SeedBudget.key_span
