import PairedWords.Residues

/-! A full cell computes the same scalar as the whole torus, without any estimate whose constant grows with the number of translates. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.ActualFiniteSU2OverlapU01 LatticeMove
variable {n m : ℕ} [NeZero n]

theorem swap_means {I J : Type} [Fintype I] [Fintype J] (F : I → J → ℂ) :
    cellMean (fun i => cellMean (F i)) = cellMean (fun j => cellMean (fun i => F i j)) := by
  simp only [cellMean,← Finset.sum_div]
  rw [Finset.sum_comm,div_right_comm]

theorem PeriodicCell.value [NeZero m] {F : Site n → ℂ} (h : PeriodicCell m F)
    (s : Direction) (x : Site n) :
    cellMean (fun j : Ranges m => F (shiftSite (steps s j) x)) = cellMean F := by
  let G := fun y (j : Ranges m) => F (shiftSite (steps s j) y)
  calc
    cellMean (G x) = cellMean (fun y => cellMean (G y)) := by
      have he : ∀ y, cellMean (G y) = cellMean (G x) := fun y => h.same s y x
      simp only [he,cell_const]
    _ = cellMean F := by
      rw [swap_means]
      simp only [G,mean_equiv,cell_const]

#print axioms PairedWords.swap_means
#print axioms PairedWords.PeriodicCell.value

end PairedWords
end
