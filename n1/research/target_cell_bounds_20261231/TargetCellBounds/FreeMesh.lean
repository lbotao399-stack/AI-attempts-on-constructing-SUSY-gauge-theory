import TargetCellBounds.BadWalls
import TargetCellBounds.OpenCells

/-! One mesh residue avoids every wall constraint in a direction, regardless of the positions. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {k M : ℕ} {h : ℝ} {l u : Fin k → ℝ}


theorem good_shift (M : ℕ) [NeZero M] (hh : 0 < h)
    (hi : ∀ i, l i ≤ u i)
    (hs : (∑ i, (u i - l i + h)) < (M:ℝ)*h) :
    ∃ j : ZMod M, ∀ i, j ∉ bad M h (l i) (u i) := by
  let B := fun i => bad M h (l i) (u i)
  let S := Finset.univ.biUnion B
  have hb : (S.card : ℝ)*h ≤ ∑ i, (u i - l i + h) := by
    have he : S.card ≤ ∑ i, (B i).card := Finset.card_biUnion_le
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hh.le).trans ?_
    rw [Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => bad_bound M hh (hi i)
  have hlt := lt_of_mul_lt_mul_right (hb.trans_lt hs) hh.le
  have he : S.card < (Finset.univ : Finset (ZMod M)).card := by
    rw [Finset.card_univ,ZMod.card]
    exact_mod_cast hlt
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card he
  exact ⟨j,fun i h' => hj (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h'⟩)⟩

theorem place_axis (M : ℕ) [NeZero M] (hh : 0 < h)
    (hi : ∀ i, l i ≤ u i)
    (hs : (∑ i, (u i - l i + h)) < (M:ℝ)*h) :
    ∃ (j : ZMod M) (q : Fin k → ℤ),
      ∀ i, j.val*h + (M:ℝ)*h*q i < l i ∧ u i < j.val*h + (M:ℝ)*h*(q i+1) := by
  obtain ⟨j,hj⟩ := good_shift M hh hi hs
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have he := fun i => contains_interval (s := j.val*h) (t := (M:ℝ)*h)
    (by positivity) (hi i) (fun z hz => hj i (bad_of_hit M j z hh hz.1 hz.2))
  choose q hq using he
  exact ⟨j,q,hq⟩

end
end TargetReconstruction.Cells
