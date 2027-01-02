import LiteralTree.Label

/-! The successor of the actual lifted base equals the next tree endpoint in the same box, using the translated embedding on a crossing. -/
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

omit [NeZero l] in
theorem delta {q : ℕ} {v : JointBox.Offset} (h : fits q v) (t : Box p) :
    lift R (insertAt h t) = lift R t + fun j => (v j : ℤ) := by
  funext j
  simp only [lift,insertAt,Pi.add_apply]
  omega

theorem inside (h : ¬crosses l m o x i) :
    up (insertAt (lower l) (label J x)) i =
      insertAt (lower l) (label J (advance x i)) := by
  apply AxialSupply.injective R
  rw [AxialSupply.lifted R (JointBox.space (lower l) (open_label x i J)),
    delta,delta,shift_label,shift_label]
  funext j
  have a := new_shift x i j
  simp only [if_neg h,add_zero] at a
  simp only [Pi.add_apply,JointBox.origin,Nat.cast_zero,add_zero,a]
  rfl

theorem across (h : crosses l m o x i) :
    up (insertAt (lower l) (label J x)) i =
      insertAt (side l i) (label J (advance x i)) := by
  apply AxialSupply.injective R
  rw [AxialSupply.lifted R (JointBox.space (lower l) (open_label x i J)),
    delta,delta,shift_label,shift_label]
  funext j
  have a := new_shift x i j
  rw [if_pos h] at a
  simp only [Pi.add_apply,JointBox.walk,JointBox.origin,zero_add,Nat.cast_zero,add_zero,
    Nat.cast_ite]
  exact a.symm

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.delta
#print axioms XuGap.LiteralTree.inside
#print axioms XuGap.LiteralTree.across
