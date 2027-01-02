import LiteralTree.Carry

/-! Represent every fine site in its own centered patch by its signed remainder. No injectivity of the periodic projection is needed. -/
namespace XuGap.LiteralTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualNativeLocalGapRow851
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open Step17Source.Occupied.HardTwo (FrameOrder actualOrderedLiftRoute)
open AxialSupply (Box room up site lift)
open AxialCopies (distance relative left_iso right_iso)
open PatchPaths (edge links edge_nonneg)
open scoped Classical
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (cell center shift source root crosses)
open JointBox (insertAt lower side fits)
open Step17Source.Occupied.HardTwo
variable {l m J : ℕ} [NeZero l] [NeZero m]
    (x : Site (l*m)) (i : Fin 4)
local notation "o" => center l
local notation "u" => Guarded.offset l m (center l)
local notation "R" => actualOldNativeT0Radius432 l J
local notation "p" => (2*R+1:ℕ)
local notation "P" => (p+2*l)
local notation "a₀" => actualOldNativeT0Root432 l J
local notation "y" => cell l m (AxialCopies.center l) x

theorem margin (l J : ℕ) [NeZero l] :
    l+1 ≤ actualOldNativeT0Radius432 l J := by
  have h := Nat.pos_of_ne_zero (NeZero.ne l)
  rw [actualOldNativeT0Radius432,add_mul]
  omega

def label (J : ℕ) (x : Site (l*m)) : ActualOldNativeT0Label432 l J :=
  fun j => ⟨(u (anchor x) j).val + actualOldNativeT0Radius432 l J - l/2, by
    have h := ZMod.val_lt (u (anchor x) j)
    have a := margin l J
    omega⟩

omit [NeZero m] in
theorem shift_label (J : ℕ) :
    lift (actualOldNativeT0Radius432 l J) (label J x) = AxialCopies.shift l m x := by
  funext j
  have a := margin l J
  simp only [lift,label,AxialCopies.shift,AxialCopies.center]
  omega

theorem site_label (J : ℕ) :
    site (actualOldNativeT0Radius432 l J) (source l m x) (label J x) = x := by
  apply Guarded.anchor_injective
  rw [← PhysicalComparison.projected,shift_label]
  exact AxialCopies.decomposition x

omit [NeZero m] in
theorem open_label (J : ℕ) : room (label J x) i := by
  have h := ZMod.val_lt (u (anchor x) i)
  have a := margin l J
  simp only [room,label]
  omega

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.margin
#print axioms XuGap.LiteralTree.label
#print axioms XuGap.LiteralTree.shift_label
#print axioms XuGap.LiteralTree.site_label
#print axioms XuGap.LiteralTree.open_label
