import WilsonPatch.TreeOrder

/-!
# A strict elimination order including the winding links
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

def bandNo (h j : Fin 4) : ℕ :=
  if h < j then 2*(4-h.val) else 2*(4-j.val)+1

def priority (l : Link n) := bandNo (lead (endpoint l)) l.2 * (4*n) + address (endpoint l)

theorem pr_in (z : Site n) (j : Fin 4) :
    priority (incoming z j) = bandNo (lead z) j * (4*n) + address z := by
  rw [priority,head_in];rfl

theorem next_lead (z : Site n) {i k : Fin 4} (q : retreat z i ≠ 0)
    (h : k ≤ lead z) (p : k ≤ i) : k ≤ lead (retreat z i) := by
  by_contra! a
  have e := lead_nz q
  rw [other_coord z (a.trans_le p).ne.symm] at e
  exact (not_le_of_gt a) (h.trans (lead_le e))

theorem step_down (z : Site n) (j : Fin 4) (p : z ≠ 0)
    (c : incoming (retreat z (lead z)) j ∈ pivots n) :
    priority (incoming (retreat z (lead z)) j) < priority (incoming z j) := by
  obtain ⟨q,e⟩ := (chosen_in _ _).mp c
  have v := next_lead z q le_rfl le_rfl
  have a : bandNo (lead (retreat z (lead z))) j ≤ bandNo (lead z) j := by
    unfold bandNo
    split_ifs <;> omega
  rw [pr_in,pr_in]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (4*n) a)
    (Nat.lt_of_succ_le (address_step z _ (lead_nz p)).le)

theorem across_down (z : Site n) (j : Fin 4) (p : z ≠ 0) (e : lead z ≠ j)
    (c : incoming (retreat z j) (lead z) ∈ pivots n) :
    priority (incoming (retreat z j) (lead z)) < priority (incoming z j) := by
  obtain ⟨q,t⟩ := (chosen_in _ _).mp c
  have u : coord (retreat z j) (lead z) ≠ 0 := by
    rw [other_coord _ e.symm]
    exact lead_nz p
  have b := lt_of_le_of_ne (lead_le u) t
  have a := next_lead z q (min_le_left _ j) (min_le_right _ _)
  have v : bandNo (lead (retreat z j)) (lead z) + 1 ≤ bandNo (lead z) j := by
    unfold bandNo
    rw [min_def] at a
    split at a <;> split_ifs <;> omega
  have m := Nat.mul_le_mul_right (4*n) v
  rw [Nat.succ_mul] at m
  rw [pr_in,pr_in]
  exact lt_of_lt_of_le (Nat.add_lt_add_left (address_bound _) _) (m.trans (Nat.le_add_right _ _))

def Earlier (p r : Link n) : Prop := r ∈ pivots n → priority r < priority p

theorem distinct {p r : Link n} (h : p ∈ pivots n) (a : Earlier p r) : r ≠ p := by
  intro e
  subst r
  exact lt_irrefl _ (a h)

theorem rooted (z : Site n) (i : Fin 4) :
    Earlier (incoming z i) (incoming z (lead z)) :=
  fun h => False.elim (((chosen_in z (lead z)).mp h).2 rfl)

#print axioms XuGap.MagneticGrid.WilsonPatch.bandNo
#print axioms XuGap.MagneticGrid.WilsonPatch.priority
#print axioms XuGap.MagneticGrid.WilsonPatch.pr_in
#print axioms XuGap.MagneticGrid.WilsonPatch.next_lead
#print axioms XuGap.MagneticGrid.WilsonPatch.step_down
#print axioms XuGap.MagneticGrid.WilsonPatch.across_down
#print axioms XuGap.MagneticGrid.WilsonPatch.Earlier
#print axioms XuGap.MagneticGrid.WilsonPatch.distinct
#print axioms XuGap.MagneticGrid.WilsonPatch.rooted

end XuGap.MagneticGrid.WilsonPatch
