import ExactContacts.Site
import ExactContacts.Occurrences
import LatticeDag.Ordered.Bridge

/-! # Identification with the original ordered observable at every word length -/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag.Ordered
namespace ExactContacts
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem original_list (l : List (Slot n)) :
    orderWord l = wick (fun _ => true) (charge (n := n)) (letters l) := by
  cases l with
  | nil => rw [orderWord,letters_nil,wick_one]
  | cons x l =>
    rw [orderWord,wick_erase,original_list l]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [original_list (l.eraseIdx j)]
    rfl
termination_by l.length
decreasing_by all_goals simp_wf <;> exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

omit [NeZero n] in
theorem original_map :
    (order (n := n)) = wick (fun _ => true) (charge (n := n)) := by
  suffices h : (fun l : List (Slot n) => orderWord l) =
      wickList (fun _ => true) (charge (n := n)) by
    change extend (fun l => orderWord l) = _
    rw [h]; rfl
  funext l
  rw [original_list,wick_letters]

theorem original_site (U : Config n) (x : Site n) (P : Raw) :
    order (FreeAlgebra.lift ℂ (factorAt U x) P) =
      FreeAlgebra.lift ℂ (factorAt U x) (wick fermion (pairAt U x) P) := by
  rw [original_map,wick_site]

end ExactContacts
