import TwistedVacuum.Orientation
import TwistedVacuum.TwoSides

/-! The product is an oriented unit empty vector on the filled column, for every order of the pairs. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ}

theorem unfill_star (i : Seat n) : (unfill i)ᴴ = pairPlus i := by
  rw [unfill,Matrix.conjTranspose_neg,two_star,neg_neg]
  rfl

theorem empty_isometry (l : List (Seat n)) (hl : l.Nodup) (T : Carrier (Slot n)) :
    (bitFermions occupation).vacuum
      (T * ((l.map unfill).prodᴴ * (l.map unfill).prod)) =
        (bitFermions occupation).vacuum T := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h := occupied_orientation n
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    have hd : ∀ j ∈ l, i ≠ j := fun j hj e => hi (e ▸ hj)
    have hu := commute_list (v := unfill) (fun j hj => h.uv i j (hd j hj))
    have hv := commute_list (v := unfill) (fun j hj => h.vv i j (hd j hj))
    have hc := hu.2.mul_left hv.2
    simp only [List.map_cons,List.prod_cons,Matrix.conjTranspose_mul,unfill_star]
    rw [mul_assoc (l.map unfill).prodᴴ,← mul_assoc (pairPlus i),hc.eq,
      ← mul_assoc,← mul_assoc,h.refill,mul_assoc,ih ht]

theorem empty_unit (n : ℕ) :
    (bitFermions occupation).vacuum ((emptyProduct n)ᴴ * emptyProduct n) = 1 := by
  have h := empty_isometry (seats n) (Finset.nodup_toList _) 1
  rw [one_mul] at h
  exact h.trans (bit_filled occupation).normalized

theorem act_empty' (i : Slot n) (l : List (Seat n)) (j : Seat n) (hj : j ∈ l)
    (he : i = seat 0 j ∨ i = seat 1 j) : act false i * (l.map unfill).prod = 0 := by
  induction l with
  | nil => simp at hj
  | cons k l ih =>
    rw [List.map_cons,List.prod_cons,← mul_assoc]
    rcases List.mem_cons.mp hj with h|h
    · subst k
      rw [unfill,mul_neg,empty_pair false _ _ _ he,neg_zero,zero_mul]
    · have hc : Commute (act false i) (unfill k) :=
        (commutes_two false false i (seat 0 k) (seat 1 k) (.inl rfl) (.inl rfl)).neg_right
      rw [hc.eq,mul_assoc,ih h,mul_zero]

theorem empty_annihilated (i : Slot n) (T : Carrier (Slot n)) :
    (bitFermions occupation).vacuum (T * (act false i * emptyProduct n)) = 0 := by
  by_cases hi : occupation i = true
  · let j := (i.1,i.2.2)
    have hj : j ∈ seats n := Finset.mem_toList.mpr (Finset.mem_univ _)
    have he : i = seat 0 j ∨ i = seat 1 j := by
      rcases i with ⟨x,b,c⟩
      fin_cases b <;> first | exact .inl rfl | exact .inr rfl | contradiction
    rw [emptyProduct,act_empty' _ _ _ hj he,mul_zero,map_zero]
  · have he : Commute (act false i) (emptyProduct n) :=
      (commute_list (l := seats n) (v := unfill) (fun j _ =>
        (commutes_two false false i (seat 0 j) (seat 1 j) (.inl rfl) (.inl rfl)).neg_right)).2
    rw [he.eq,← mul_assoc]
    exact (bit_filled occupation).right (false,i)
      (show false = occupation i by cases h : occupation i <;> simp_all) _

#print axioms TwistedVacuum.unfill_star
#print axioms TwistedVacuum.empty_isometry
#print axioms TwistedVacuum.empty_unit
#print axioms TwistedVacuum.act_empty'
#print axioms TwistedVacuum.empty_annihilated

end TwistedVacuum
end
