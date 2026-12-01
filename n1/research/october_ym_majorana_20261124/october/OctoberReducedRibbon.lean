-- SPDX-License-Identifier: Apache-2.0
import OctoberRibbonFaces

/-! Remove inverse edge pairs before charging the October ribbon to its plaquettes. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson

/-- Cancel a leading step against the already reduced tail when possible. -/
def reduceRibbon : Walk → Walk
  | [] => []
  | d :: w => match reduceRibbon w with
    | [] => [d]
    | e :: tail => if e = d.rev then tail else d :: e :: tail

private theorem reduce_cons_cases (d : Step) (w : Walk) :
    reduceRibbon (d :: w) = d :: reduceRibbon w ∨
    ∃ tail, reduceRibbon w = d.rev :: tail ∧ reduceRibbon (d :: w) = tail := by
  cases h : reduceRibbon w with
  | nil => exact Or.inl (by simp [reduceRibbon,h])
  | cons e tail =>
    by_cases he : e = d.rev
    · subst e; exact Or.inr ⟨tail,rfl,by simp [reduceRibbon,h]⟩
    · exact Or.inl (by simp [reduceRibbon,h,he])

/-- The output has no adjacent inverse steps. -/
theorem reduceRibbon_chain (w : Walk) : (reduceRibbon w).IsChain (fun d e => e ≠ d.rev) := by
  induction w with
  | nil => simp [reduceRibbon]
  | cons d w ih =>
    cases hw : reduceRibbon w with
    | nil => simp [reduceRibbon,hw]
    | cons e tail =>
      rw [hw] at ih
      by_cases h : e = d.rev
      · simpa [reduceRibbon,hw,h] using ih.tail
      · simpa [reduceRibbon,hw,h] using List.isChain_cons_cons.mpr ⟨h,ih⟩

theorem reduceRibbon_stop {R : Type*} [AddCommGroup R] [One R] (w : Walk) (x : Four R) :
    stop x (reduceRibbon w) = stop x w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rcases reduce_cons_cases d w with h | ⟨tail,hw,h⟩
    · rw [h]; exact ih _
    · rw [h, stop, ← ih (x+d.vec), hw, stop, Step.vec_rev, add_neg_cancel_right]

theorem reduceRibbon_travel {R K : Type*} [AddCommGroup R] [One R] [Group K]
    (U : Links R K) (w : Walk) (x : Four R) : travel U x (reduceRibbon w) = travel U x w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rcases reduce_cons_cases d w with h | ⟨tail,hw,h⟩
    · simp only [h,travel,ih]
    · rw [h, travel, ← ih (x+d.vec), hw, travel, Step.read_rev, Step.vec_rev,
        add_neg_cancel_right, mul_inv_cancel_left]

/-- Zip with the visited sites before taking a sublist: the embedding retains the original base. -/
theorem reduceRibbon_visits {R : Type*} [AddCommGroup R] [One R] (w : Walk) (x : Four R) :
    ((reduceRibbon w).zip (visits x (reduceRibbon w))).Sublist (w.zip (visits x w)) := by
  induction w generalizing x with
  | nil => exact .slnil
  | cons d w ih =>
    have ht := ih (x+d.vec)
    rcases reduce_cons_cases d w with h | ⟨tail,hw,h⟩
    · simp only [h,visits,List.zip_cons_cons]; exact ht.cons_cons _
    · rw [hw] at ht
      simp only [visits,List.zip_cons_cons,Step.vec_rev,add_neg_cancel_right] at ht
      rw [h]; simp only [visits,List.zip_cons_cons]
      exact ((List.sublist_cons_self _ _).trans ht).cons _

/-- The original holonomy is bounded by the surviving faces, with arbitrary revisits allowed. -/
theorem reduced_walk_plaquette_ribbon {G : Gauge} (U : CoverConfig G) (x : Cover) (w : Walk) (j : Axis) :
    G.chord (travel U x w * U (stop x w,j) *
      (travel (fun e => U (e.1+step j,e.2)) x w)⁻¹ * (U (x,j))⁻¹) ≤
      (List.zipWith (fun d y => G.chord (travel U (d.used y).1 (square d.dir j)))
        (reduceRibbon w) (visits x (reduceRibbon w))).sum := by
  simpa only [reduceRibbon_travel,reduceRibbon_stop] using walk_plaquette_ribbon U x (reduceRibbon w) j

#print axioms reduceRibbon_chain
#print axioms reduceRibbon_stop
#print axioms reduceRibbon_travel
#print axioms reduceRibbon_visits
#print axioms reduced_walk_plaquette_ribbon
end OctoberRecovery
