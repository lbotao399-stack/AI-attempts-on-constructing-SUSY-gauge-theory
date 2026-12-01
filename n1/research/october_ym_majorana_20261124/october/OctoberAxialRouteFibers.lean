-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Pick

/-! Counted endpoints and transported links of an unrestricted October coordinate path. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Axial YM.Lattice YM.Wilson Function Finset

theorem counted_route_end (x y z : Cover) (l : List Axis) (i : Axis) :
    stop z (axisRoute x y l) i = z i + (l.count i : ℤ) * (y i - x i) := by
  induction l generalizing z with
  | nil => simp [axisRoute, stop]
  | cons a l ih =>
    rw [show axisRoute x y (a :: l) = straight a (y a - x a) ++ axisRoute x y l from rfl,
      stop_append, straight_stop, ih]
    by_cases h : a = i
    · subst a
      simp [add_mul]
      ring
    · simp [h, Ne.symm h]

theorem recovered_axisRoute_end (x y z : Cover) (l : List Axis) (h : l.Nodup) :
    stop z (axisRoute x y l) = fun i => z i + if i ∈ l then y i - x i else 0 := by
  funext i
  rw [counted_route_end]
  by_cases hi : i ∈ l
  · simp [hi, List.count_eq_one_of_mem h hi]
  · simp [hi, List.count_eq_zero_of_not_mem hi]

theorem recovered_axial_endpoint (p x : Cover) (l : List Axis) (h : l.Nodup)
    (he : ∀ i ∉ l, p i = x i) : stop p (axisRoute p x l) = x := by
  rw [recovered_axisRoute_end p x p l h]
  funext i
  by_cases hi : i ∈ l <;> simp [hi, he i]

theorem recovered_route_end (x y : Cover) (l : Order) : stop x (route x y l) = y := by
  apply recovered_axial_endpoint x y (allAxes l) ((List.nodup_finRange _).map l.injective)
  intro i hi
  exact False.elim (hi (List.mem_map.mpr ⟨l.symm i, List.mem_finRange _, l.apply_symm_apply _⟩))

theorem traveller_successor {G : Gauge} (U : CoverConfig G) (p x : Cover)
    (l : List Axis) (j : Axis) (hj : j ∉ l) :
    traveller (l ++ [j]) U p (x + step j) =
      traveller (l ++ [j]) U p x * U (stop p (axisRoute p x (l ++ [j])), j) := by
  have first : axisRoute p (x + step j) l = axisRoute p x l :=
    axis_route_support _ _ _ l fun i hi => by
      have ne : i ≠ j := fun e => hj (e ▸ hi)
      simp [ne]
  have one (y : Cover) : axisRoute p y [j] = straight j (y j - p j) := by simp [axisRoute]
  have diff : (x + step j : Cover) j - p j = (x j - p j) + 1 := by simp [add_sub_right_comm]
  simp only [traveller, axisRoute_append, first, one, diff, travel_append, stop_append,
    straight_stop, carry_succ, mul_assoc]

theorem recovered_vertical {G : Gauge} {r o x p l j z} (hj : j ∉ l) (hl : List.Nodup l)
    (hx : x ∈ slab r o (l ++ [j])) (hp : p ∈ slab r (update o j z) l)
    (U : CoverConfig G) : gauge (traveller (l ++ [j]) U p) U (x,j) = 1 := by
  have hp' := ((lower_pin hj _).mp hp).1
  have nd : (l ++ [j]).Nodup := List.nodup_append.mpr
    ⟨hl, by simp, fun i hi k hk e => hj ((e.trans (List.mem_singleton.mp hk)) ▸ hi)⟩
  have endx := recovered_axial_endpoint p x (l ++ [j]) nd fun i hi =>
    ((slab_iff.mp hp').2 i hi).trans ((slab_iff.mp hx).2 i hi).symm
  unfold Lattice.gauge
  rw [traveller_successor U p x l j hj, endx]
  group

#print axioms counted_route_end
#print axioms traveller_successor
#print axioms recovered_vertical
end OctoberRecovery
