import Paper.Step08
noncomputable section
namespace Paper.Ladder
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.CF.Tulip YM.Tree Filter Finset

/-- At startup a fixed smooth cutoff may be chosen inside the absolute repair
threshold, independently of the running regular/forced split. The repaired
background is then literally the original background, even in forced packets. -/
theorem loom_eq_if_repair_unflagged {P : Setting} {m : ℕ+} {k : ℕ}
    (H : Ladder P m k) (j : ℕ) (V : GaugeConfig (H.side j)) (τ : Ids (H.side j))
    (he : RG.flags P.J.k V = ∅) : H.loom j (V,τ) = V := by
  funext i
  refine (H.smooth j).paid.lamp V τ i ?_
  rw [he]
  exact Finset.disjoint_empty_left _

#print axioms loom_eq_if_repair_unflagged
end Paper.Ladder
