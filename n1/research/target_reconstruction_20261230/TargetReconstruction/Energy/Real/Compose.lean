import TargetReconstruction.Statements.EnergyReal
import TargetReconstruction.ProductInputs

/-! Smoothness of the partition quotient gives the model estimates. The real selection then yields an array with energies tending to zero, which gives the conditional root. -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper Set
open scoped Topology
noncomputable section

namespace Energy

theorem Partitions.RealEstimates.good {P : Partitions} (E : P.RealEstimates) (S : QuotientSmooth) : P.model.GoodReal where
  R := E.R
  lo := E.lo
  hi := E.hi
  C₁ := E.C₁
  space := E.space
  one i := one_le_pow₀ ((one_le_div (P.period 0)).2 (P.first i))
  volume i := by
    have h : 3 * (P.p i / P.p 0) ≤ P.p (i + P.k) / P.p 0 := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (P.third i) (P.period 0).le
    have h0 : 0 ≤ P.p i / P.p 0 := (div_pos (P.period i) (P.period 0)).le
    calc 81 * (P.p i / P.p 0)^4 = (3 * (P.p i / P.p 0))^4 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h 4
  size := E.size
  real i N δ h := by
    have hA := partitionA_pos (P.n i N) P.cutoff (P.b i N δ).re
    have hP := partitionP_nonneg (P.n i N) P.cutoff (P.b i N δ).re
    refine ⟨?_, ?_, ?_, ?_, P.bare i N δ h⟩
    · change (P.F i N δ).im = 0
      rw [P.F_eq i N δ h, ofReal_im]
    · change 0 < (P.F i N δ).re
      rw [P.F_eq i N δ h, ofReal_re]
      positivity
    · change (P.FP i N δ).im = 0
      rw [P.FP_eq i N δ h, ofReal_im]
    · change 0 ≤ (P.FP i N δ).re
      rw [P.FP_eq i N δ h, ofReal_re]
      positivity
  ratio i N δ h := by
    change partitionP _ _ _ / partitionA _ _ _ = (P.FP i N δ).re / (P.F i N δ).re
    rw [P.F_eq i N δ h, P.FP_eq i N δ h, ofReal_re, ofReal_re, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    rfl
  twist := E.twist
  floor := E.floor
  smooth i N x _ := S (P.n i N) P.c P.cutoff (P.b i N x).re
  rate := E.rate
  same i N := by
    change (fun β => partitionP (P.n (i + P.k) N) P.c β / partitionA (P.n (i + P.k) N) P.c β) = _
    rw [P.same]
    rfl
  shift := E.shift
  sign := E.sign

end Energy

/-- Choose the cutoffs before the coupling. The smallness bound passes to each cutoff limit at all sufficiently late periods. -/
theorem RealInputs.select {Q : ∀ {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}, ArrayCore c p N β e → Prop}
    (I : RealInputs Q) (S : Energy.QuotientSmooth) (T : Energy.SelectionReal) :
    ∃ δ ∈ Ioo I.P.lo I.P.hi, ∃ c q : ℕ → ℕ, StrictMono c ∧ StrictMono q ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∃ a : ArrayCore I.P.c (fun m => I.P.p (q m)) (fun m n => I.P.n (q m) (c n)) (fun m n => (I.P.b (q m) (c n) δ).re) e, Q a := by
  obtain ⟨c, q, hc, hq, H, r, all⟩ := T I.P.model (I.estimates.good S)
  obtain ⟨z, hz, arrays⟩ := I.arrays c q hc hq
  have window : volume I.P.model.window ≠ 0 := by
    have h0 := I.estimates.C₁
    have h1 := I.estimates.space
    change volume (Icc (I.P.lo + I.P.C₁) (I.P.hi - I.P.C₁)) ≠ 0
    simp only [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  haveI : NeBot (ae (volume.restrict I.P.model.window)) := ae_neBot.2 fun h => window (Measure.restrict_eq_zero.1 h)
  obtain ⟨δ, ⟨hI, hA, small, s, hs, B, hB⟩, hT⟩ := (all.and arrays).exists
  have seen (m : ℕ) : I.P.model.Seen δ (q (s m)) (c ∘ z) (H (s m) δ) (r (s m) δ) := by
    have h := (hA (s m)).1
    exact ⟨h.pos, h.vacuum.comp hz.tendsto_atTop, h.ratio.comp hz.tendsto_atTop⟩
  obtain ⟨t, v, ht, hv, e, he, A⟩ := hT s hs (fun m => H (s m) δ) (fun m => r (s m) δ) B seen hB
  refine ⟨δ, hI, c ∘ z ∘ t, q ∘ s ∘ v, hc.comp (hz.comp ht), hq.comp (hs.comp hv), e, ?_, A⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(hs.comp hv).tendsto_atTop.eventually (small (ε / 2) (half_pos hε))] with m hm
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (le_of_tendsto (he m).abs ((hz.comp ht).tendsto_atTop.eventually hm)) (half_lt_self hε)

/-- The conditional root from the real estimates and the bounds on products. -/
theorem rootFromReal_of (S : Energy.QuotientSmooth) (T : Energy.SelectionReal) : RootFromReal := by
  rintro pos ⟨I⟩
  obtain ⟨δ, hI, c, q, hc, hq, e, he, A, Q⟩ := I.select S T
  have hqs := hq.tendsto_atTop
  have hct := hc.tendsto_atTop
  exact A.root pos Q he I.P.cutoff (fun m => I.P.period _) (I.P.periods.comp hqs)
    (I.P.cells.imp fun ℓ h => ⟨h.1, hqs.eventually h.2⟩) (fun m => (I.P.sites _).comp hct)
    (fun m => (I.estimates.weak _ δ (Ioo_subset_Icc_self hI)).comp hct) fun m => hct.eventually (I.even _)

end
end TargetReconstruction
