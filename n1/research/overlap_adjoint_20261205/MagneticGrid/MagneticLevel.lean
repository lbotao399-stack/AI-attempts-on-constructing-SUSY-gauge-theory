import OrbitFibers

/-!
# Fourier momentum at an ordinary seam and at its reflection
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {n r m : ℕ} [NeZero n]

abbrev Plane (n : ℕ) := ZMod n × ZMod n

def jump (x : ZMod n) (m : ZMod n) := if x.val+1=n then m else 0

def ratchet (m : ZMod n) : Equiv.Perm (Plane n) where
  toFun x := (x.1+1,x.2 - jump x.1 m)
  invFun x := (x.1-1,x.2 + jump (x.1-1) m)
  left_inv x := by simp
  right_inv x := by simp

def lifted (r : ℕ) (k : ZMod n) : ZMod (n*r) := (k.val:ZMod (n*r))*r

omit [NeZero n] in
theorem lift_mod (r a : ℕ) :
    lifted r (a:ZMod n) = (a:ZMod (n*r))*r := by
  unfold lifted
  rw [ZMod.val_natCast,←Nat.cast_mul,←Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  rw [Nat.mul_mod_mul_right,Nat.mul_mod_mul_right,Nat.mod_mod]

theorem lifted_add (r : ℕ) (x y : ZMod n) :
    lifted r (x+y) = lifted r x + lifted r y := by
  have a : ((x.val+y.val:ℕ):ZMod n) = x+y := by simp
  rw [←a,lift_mod,Nat.cast_add,add_mul]
  rfl

theorem lifted_sub (r : ℕ) (x y : ZMod n) :
    lifted r (x-y) = lifted r x - lifted r y := by
  rw [eq_sub_iff_add_eq,←lifted_add,sub_add_cancel]

theorem next_residue (x : ZMod n) :
    (x+1).val + (if x.val+1=n then n else 0) = x.val+1 := by
  have a : ((x.val+1:ℕ):ZMod n)=x+1 := by simp
  rw [←a,ZMod.val_natCast]
  split_ifs with h
  · rw [h,Nat.mod_self,zero_add]
  · have := x.val_lt
    rw [Nat.mod_eq_of_lt (by omega),add_zero]

theorem level_move (h : n=m*r) (x : ZMod n) :
    ((x+1).val:ZMod (n*r)) + lifted r (jump x m) = x.val+1 := by
  have b := congrArg (fun a : ℕ => (a : ZMod (n*r))) (next_residue x)
  simp only [Nat.cast_add,Nat.cast_one] at b
  rw [←b,jump]
  split_ifs
  · rw [lift_mod,←Nat.cast_mul,←h]
  · simp [lifted]

def straight (h : n=m*r) : Orbit (Plane n) (n*r) where
  forward := ratchet (m:ZMod n)
  level x := x.1.val - lifted r x.2
  step x := by
    change ((x.1+1).val:ZMod (n*r)) - lifted r (x.2 - jump x.1 m) = _
    rw [lifted_sub]
    linear_combination level_move h x.1

def reversed (h : n=m*r) : Orbit (Plane n) (n*r) where
  forward := (ratchet (-(m:ZMod n))).symm
  level x := -(x.1.val:ZMod (n*r)) - lifted r x.2
  step x := by
    obtain ⟨y,rfl⟩ := (ratchet (-(m:ZMod n))).surjective x
    rw [Equiv.symm_apply_apply]
    have j : jump y.1 (-(m:ZMod n)) = -jump y.1 (m:ZMod n) := by
      unfold jump
      split <;> simp
    change -_ - _ = -((y.1+1).val:ZMod (n*r)) - lifted r (y.2 - jump y.1 (-(m:ZMod n))) + 1
    rw [j,sub_neg_eq_add,lifted_add]
    linear_combination level_move h y.1

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.lift_mod
#print axioms XuGap.MagneticGrid.lifted_add
#print axioms XuGap.MagneticGrid.lifted_sub
#print axioms XuGap.MagneticGrid.next_residue
#print axioms XuGap.MagneticGrid.level_move
