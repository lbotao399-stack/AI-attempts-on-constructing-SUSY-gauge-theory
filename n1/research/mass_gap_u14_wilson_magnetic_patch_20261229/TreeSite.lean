import XuGap.ActualU1WilsonFrameU01

/-!
# Incoming links, rooted sites and steps with no wrap
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 coord advance)
open XuGap.ActualMicroscopicRowsU01 (retreat retreat_advance)
open XuGap.ActualU1WilsonFrameU01 (advance_retreat advance_coord_other)
variable {n : ℕ} [NeZero n]

def incoming (z : Site n) (j : Fin 4) : Link n := (retreat z j,j)

def endpoint (l : Link n) : Site n := advance l.1 l.2

theorem head_in (z : Site n) (i : Fin 4) : endpoint (incoming z i) = z :=
  advance_retreat _ _

theorem in_head (l : Link n) : incoming (endpoint l) l.2 = l := by
  simp [incoming,endpoint,retreat_advance]

theorem other_coord (z : Site n) {i j : Fin 4} (h : i ≠ j) :
    coord (retreat z i) j = coord z j := by
  have a := advance_coord_other (retreat z i) i j h
  rwa [advance_retreat,eq_comm] at a

theorem own_coord (z : Site n) (i : Fin 4) :
    coord (retreat z i) i = coord z i - 1 := by
  fin_cases i <;> rfl

theorem back_comm (z : Site n) (i j : Fin 4) :
    retreat (retreat z i) j = retreat (retreat z j) i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem own_step (z : Site n) (i : Fin 4) (h : coord z i ≠ 0) :
    (coord (retreat z i) i).val + 1 = (coord z i).val := by
  rw [own_coord]
  have p : 0 < (coord z i).val := Nat.pos_of_ne_zero (fun a => h (Fin.ext a))
  have r := (coord z i).isLt
  have t : 1 < n := by omega
  rw [Fin.sub_val_of_le (show (1:Fin n) ≤ coord z i by
    rw [Fin.le_def,Fin.val_one' n,Nat.mod_eq_of_lt t];exact p),Fin.val_one' n,Nat.mod_eq_of_lt t]
  omega

def address (z : Site n) := ∑ i : Fin 4, (coord z i).val

omit [NeZero n] in
theorem address_bound (z : Site n) : address z < 4*n := by
  rw [address,Fin.sum_univ_four]
  have p (i) := (coord z i).isLt
  omega

theorem address_step (z : Site n) (i : Fin 4) (h : coord z i ≠ 0) :
    address (retreat z i) + 1 = address z := by
  unfold address
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => (coord z j).val) (mem_univ i),
    add_right_comm,own_step z i h]
  congr 1
  exact sum_congr rfl fun j q => by rw [other_coord z (mem_erase.mp q).1.symm]

theorem zero_coord (i : Fin 4) : coord (0:Site n) i = 0 := by fin_cases i <;> rfl

theorem site_zero (z : Site n) (h : ∀ i, coord z i = 0) : z = 0 :=
  Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

#print axioms XuGap.MagneticGrid.WilsonPatch.incoming
#print axioms XuGap.MagneticGrid.WilsonPatch.endpoint
#print axioms XuGap.MagneticGrid.WilsonPatch.head_in
#print axioms XuGap.MagneticGrid.WilsonPatch.in_head
#print axioms XuGap.MagneticGrid.WilsonPatch.other_coord
#print axioms XuGap.MagneticGrid.WilsonPatch.own_coord
#print axioms XuGap.MagneticGrid.WilsonPatch.back_comm
#print axioms XuGap.MagneticGrid.WilsonPatch.own_step
#print axioms XuGap.MagneticGrid.WilsonPatch.address
#print axioms XuGap.MagneticGrid.WilsonPatch.address_bound
#print axioms XuGap.MagneticGrid.WilsonPatch.address_step
#print axioms XuGap.MagneticGrid.WilsonPatch.zero_coord
#print axioms XuGap.MagneticGrid.WilsonPatch.site_zero

end XuGap.MagneticGrid.WilsonPatch
