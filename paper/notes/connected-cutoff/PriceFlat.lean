import YM.Extra.WILSON_STARTUP.Residual

namespace Paper.Occupied
open YM YM.WilsonStartup
open scoped ContDiff

private theorem price_jet_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (h0 : u 0 = 0) (h1 : fderiv ℝ u 0 = 0) :
    ∀ j < 2, ftaylorSeries ℝ u 0 j = 0 := by
  intro j hj
  have hcases : j = 0 ∨ j = 1 := by omega
  rcases hcases with rfl | rfl
  · exact ContinuousMultilinearMap.ext fun _ => h0
  · apply ContinuousMultilinearMap.ext
    intro v
    simp [ftaylorSeries, h1]

/-- For orders below four, each chain-rule term either uses a vanishing
outer coefficient or evaluates the outer map on a zero inner derivative. -/
theorem price_flat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {f : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (h0 : u 0 = 0) (h1 : fderiv ℝ u 0 = 0) (hf0 : f 0 = 0)
    (hf1 : _root_.deriv f 0 = 0) : FlatAt 4 (f ∘ u) 0 := by
  have hf' : fderiv ℝ f 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    simp [hf1]
  intro j hj
  rw [iteratedFDeriv_comp (g := f) (f := u) (x := 0) (i := j)
    hf.contDiffAt hu.contDiffAt (WithTop.coe_le_coe.mpr le_top),
    h0, FormalMultilinearSeries.taylorComp]
  apply Finset.sum_eq_zero
  intro c _
  apply ContinuousMultilinearMap.ext
  intro v
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  by_cases hc : c.length < 2
  · simp [price_jet_two hf0 hf' _ hc]
  have hsmall : ∃ i, c.partSize i < 2 := by
    by_contra! hlarge
    have hcount : c.length * 2 ≤ j := calc
      c.length * 2 = ∑ _i : Fin c.length, (2 : ℕ) := by simp
      _ ≤ ∑ i, c.partSize i := Finset.sum_le_sum fun i _ => hlarge i
      _ = j := by simpa using Fintype.card_congr c.equivSigma
    omega
  obtain ⟨i, hi⟩ := hsmall
  apply ContinuousMultilinearMap.map_coord_zero _ i
  change ftaylorSeries ℝ u 0 (c.partSize i) (v ∘ c.emb i) = 0
  simp [price_jet_two h0 h1 _ hi]

end Paper.Occupied
