import TargetBilinearContacts.Pairs

/-! The diagonal test is one in the inner band and zero outside the outer band, without restrictions on the parity of the lattice size. -/

namespace TargetBilinearContacts
open Paper Filter TargetReconstruction
open scoped Real ContDiff Topology ComplexOrder
noncomputable section
variable {d h : ℝ}
open Classical
def mask (hd : 0 < d) (hh : 0 < h) (x y : Space) : ℂ :=
  ∑ z ∈ closePairs hd hh, coeff hd hh z x y

theorem split (hd : 0 < d) (hh : 0 < h) (x y : Space) :
    mask hd hh x y + ∑ z ∈ farPairs hd hh, coeff hd hh z x y = 1 := by
  unfold mask closePairs farPairs
  rw [Finset.sum_filter_add_sum_filter_not, roster2, Finset.sum_product]
  simp only [coeff, ← Finset.mul_sum, piece_sum, mul_one]

theorem mask_range (hd : 0 < d) (hh : 0 < h) (x y : Space) :
    0 ≤ mask hd hh x y ∧ mask hd hh x y ≤ 1 := by
  have a (z : Cell × Cell) : 0 ≤ coeff hd hh z x y :=
    mul_nonneg (piece_nonneg hd hh _ _) (piece_nonneg hd hh _ _)
  exact ⟨Finset.sum_nonneg fun z _ => a z, (le_add_of_nonneg_right
    (Finset.sum_nonneg fun z _ => a z)).trans (split hd hh x y).le⟩

theorem mask_inner (hd : 0 < d) (hh : 0 < h) {x y : Space} (e : near d h x y) :
    mask hd hh x y = 1 := by
  have f := split hd hh x y
  rwa [Finset.sum_eq_zero (fun _ hz => support_far hd hh hz e),add_zero] at f

theorem mask_diagonal (hd : 0 < d) (hh : 0 < h) (x : Space) :
    mask hd hh x x = 1 := by
  apply mask_inner
  exact ⟨0,by simpa [move_zero] using hh⟩

theorem mask_outer (hd : 0 < d) (hh : 0 < h) {x y : Space}
    (e : ¬ near d (13*h) x y) : mask hd hh x y = 0 := by
  refine Finset.sum_eq_zero fun z hz => ?_
  by_contra k
  exact e (support_close hd hh hz k)

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.mask
#print axioms TargetBilinearContacts.split
#print axioms TargetBilinearContacts.mask_range
#print axioms TargetBilinearContacts.mask_inner
#print axioms TargetBilinearContacts.mask_diagonal
#print axioms TargetBilinearContacts.mask_outer
