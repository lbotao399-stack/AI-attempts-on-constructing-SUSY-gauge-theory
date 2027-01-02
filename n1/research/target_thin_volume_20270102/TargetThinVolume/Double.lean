import TargetThinVolume.Pair

/-! The empty type has weight one. There are exactly two charged cells, including on the smallest positive even side. -/

namespace TargetThinVolume
noncomputable section
open TargetReconstruction.Cells TargetReconstruction.Cells.Board
open scoped BigOperators
variable {H : ℕ} [NeZero H] {X : Type} {tag : X → Bool}
  {turn : Fin 4 → X → X} {x y : X}
def fee (tag : X → Bool) (κ : ℝ) (x : X) : ℝ := if tag x then κ else 1

theorem two_cells (H : ℕ) [NeZero H] (p : tag x = true) (v : tag y = false)
    (r : tag (turn 3 x) = tag x) (κ : ℝ) :
    price H (fee tag κ) (pair H turn x y) = κ ^ 2 := by
  let S : Finset (Cell H) := {0,reflected H}
  have e : ∀ a : Cell H, fee tag κ (pair H turn x y (rep a)) =
      if a ∈ S then κ else 1 := by
    intro a
    simp only [fee,pair,reduce_rep,S,Finset.mem_insert,Finset.mem_singleton]
    by_cases u : a = 0
    · simp [u,p]
    by_cases z : a = reflected H
    · rw [if_neg u,if_pos z,r,p,if_pos rfl,if_pos (Or.inr z)]
    · simp [u,z,v]
  unfold price
  simp only [e]
  rw [← Finset.prod_filter (fun a => a ∈ S) (fun _ => κ),
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]
  rw [show S.card = 2 from Finset.card_pair (different H)]

end
end TargetThinVolume

#print axioms TargetThinVolume.fee
#print axioms TargetThinVolume.two_cells
