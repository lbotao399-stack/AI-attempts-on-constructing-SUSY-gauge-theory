import LiteralTree.Sweep

/-! The centered shift changes by one before the carry and by one minus the block side across it, including all periodic seams. -/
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
variable {l m J : ℕ} [NeZero l] [NeZero m] (odd : l = 2*(l/2)+1)
    (x : Site (l*m)) (i : Fin 4)
local notation "o" => center l
local notation "u" => Guarded.offset l m (center l)

theorem next_offset :
    u (anchor (advance x i)) i = u (anchor x) i + 1 := by
  have h : ((anchor (advance x i) i).val : ZMod l) =
      (anchor x i).val + 1 := by
    have e := congrArg (ZMod.castHom (dvd_mul_right l m) (ZMod l))
      (SignedRows.forward_site x i i)
    simp at e
    rw [ZMod.cast_eq_val,ZMod.cast_eq_val] at e
    exact e
  simp only [Guarded.offset,Int.cast_natCast,h]
  abel

theorem jump :
    (u (anchor (advance x i)) i).val + (if crosses l m o x i then l else 0)
      = (u (anchor x) i).val+1 := by
  have h := ZMod.val_lt (u (anchor x) i)
  rw [next_offset,← ZMod.natCast_zmod_val (u (anchor x) i),← Nat.cast_add_one,
    ZMod.val_natCast, ZMod.natCast_zmod_val]
  unfold crosses
  split
  next a => rw [a,Nat.mod_self,zero_add]
  next a => rw [Nat.mod_eq_of_lt (by omega),add_zero]

theorem new_shift (j : Fin 4) :
    shift l m (advance x i) j +
      (if crosses l m o x i then (if j = i then (l:ℤ) else 0) else 0) =
      shift l m x j + (if j = i then 1 else 0) := by
  by_cases h : j = i
  · subst j
    have a := jump x i
    unfold AxialCopies.shift
    rw [if_pos rfl,if_pos rfl]
    split_ifs at a ⊢ <;> omega
  simp [AxialCopies.shift,Guarded.offset,AxialCopies.other h,h]

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.next_offset
#print axioms XuGap.LiteralTree.jump
#print axioms XuGap.LiteralTree.new_shift
