import TargetBilinearContacts.Tiles

/-! The two seam parities for an even field add to a nonnegative torus partition, also at sites on the seam. -/

namespace TargetBilinearContacts
open Paper Filter TargetReconstruction
open scoped Real ContDiff Topology ComplexOrder
noncomputable section
variable {d h : ℝ}
def piece (hd : 0 < d) (hh : 0 < h) (i : Cell) (x : Space) : ℂ :=
  wrapped d true (patch hd hh i) x + wrapped d false (patch hd hh i) x

theorem wrap_sum (d : ℝ) (f : Test) (x : Space) (S : Finset Cell)
    (hS : ∀ m ∉ S, f (x + move d m) = 0) :
    wrapped d true f x + wrapped d false f x = ∑ m ∈ S, f (x + move d m) := by
  let W := fun (b : Bool) (m : Cell) => if decide (Even (∑ i, m i)) = b then
    f (x + move d m) else 0
  have k (b : Bool) (m : Cell) (hm : m ∉ S) : W b m = 0 := by simp [W,hS m hm]
  change (∑' m, W true m) + (∑' m, W false m) = _
  rw [tsum_eq_sum (k true),tsum_eq_sum (k false), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  cases e : decide (Even (∑ i, m i)) <;> simp [W,e]

theorem piece_sum (hd : 0 < d) (hh : 0 < h) (x : Space) :
    ∑ i ∈ tiles hd hh, piece hd hh i x = 1 := by
  obtain ⟨S,hS⟩ := box hd x
  have a := hS x (by simp)
  have z (m : Cell) (hm : m ∉ S) : profile hd (x + move d m) = 0 := by
    simp [profile, a m hm]
  have f (i : Cell) (m : Cell) (hm : m ∉ S) : patch hd hh i (x + move d m) = 0 :=
    (mul_eq_zero_of_left (z m hm) (profile hh (x + move d m + move h i)))
  simp only [piece, wrap_sum _ _ _ _ (f _)]
  rw [Finset.sum_comm]
  simp_rw [tile_sum]
  exact (wrap_sum d (unitTest hd) x S z).symm.trans (unit_period hd x)

theorem piece_nonneg (hd : 0 < d) (hh : 0 < h) (i : Cell) (x : Space) :
    0 ≤ piece hd hh i x := by
  obtain ⟨S,hS⟩ := box hd x
  have a := hS x (by simp)
  have f (m : Cell) (hm : m ∉ S) : patch hd hh i (x + move d m) = 0 := by
    change profile hd (x + move d m) * _ = 0
    simp [profile, a m hm]
  have r {t : ℝ} (ht : 0 < t) (y : Space) : 0 ≤ profile ht y :=
    Complex.nonneg_iff.mpr ⟨div_nonneg (window ht).nonneg
      (zero_le_one.trans (floor_one ht y)),rfl⟩
  rw [piece, wrap_sum _ _ _ _ f]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (r hd _) (r hh _)

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.piece
#print axioms TargetBilinearContacts.wrap_sum
#print axioms TargetBilinearContacts.piece_sum
#print axioms TargetBilinearContacts.piece_nonneg
