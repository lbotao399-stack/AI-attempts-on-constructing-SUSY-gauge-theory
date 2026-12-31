import YM.CF.Cubes.Refine
import YM.Lattice.Box

/-! Exact ordered signed path doubling for the actual author's raw
gauge transport and retained hard-link read. The physical support and
mask still use the original expanded raw path. -/
set_option autoImplicit false
namespace YM.Lattice
open YM

theorem actualAuthorReplicateDouble432 {α : Type*} (a : α) (k : ℕ) :
    (List.replicate k a).flatMap (fun x => [x,x]) =
      List.replicate (2*k) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, Nat.mul_succ]
    rw [show 2*k+2=2+2*k by omega, List.replicate_add] <;> rfl

theorem actualAuthorStraightDouble432 (a : Axis) (d : ℤ) :
    straight a (2*d) = (straight a d).flatMap (fun x => [x,x]) := by
  unfold straight
  have h : decide (2*d<0) = decide (d<0) := by
    by_cases h : d<0
    · have h' : 2*d<0 := by omega
      simp [h,h']
    · have h' : ¬ 2*d<0 := by omega
      simp [h,h']
  rw [Int.natAbs_mul, h, actualAuthorReplicateDouble432] <;> rfl

theorem actualAuthorRouteDouble432 (z : Cover) (o : Order) :
    route 0 ((2:ℕ) • z) o = (route 0 z o).flatMap (fun x => [x,x]) := by
  unfold route axisRoute
  rw [List.flatMap_assoc]
  congr 1
  funext a
  simpa only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.zero_apply,
    sub_zero] using actualAuthorStraightDouble432 a (z a)

end YM.Lattice

namespace YM.CF.Cube
open YM Lattice Lat
variable {N : Side} {K : Type*} [Group K]

theorem actualAuthorHardRouteTransport432 (U : RLink (More N) K)
    (x : Site N) (z : Cover) (o : Order) :
    travel U (node x) (route 0 ((2:ℕ) • z) o) =
      travel (links U) x (route 0 z o) := by
  rw [actualAuthorRouteDouble432]
  exact (deep U x (route 0 z o)).symm

end YM.CF.Cube

#print axioms YM.Lattice.actualAuthorRouteDouble432
#print axioms YM.CF.Cube.actualAuthorHardRouteTransport432
