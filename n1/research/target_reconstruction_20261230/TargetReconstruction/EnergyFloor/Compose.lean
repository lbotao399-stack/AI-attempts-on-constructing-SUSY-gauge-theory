import TargetReconstruction.Statements.EnergyFloor
import TargetReconstruction.ProductInputs
import TargetReconstruction.Energy.Slope.Points

/-! `Estimates` gives `FloorEstimates`, and `RootFromFloor` follows from the closed statement `SelectionFloor`. -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper Set
open scoped Topology
noncomputable section

namespace Energy

/-- The old clauses give the new one, at all periods and all cutoffs. -/
theorem Partitions.Estimates.floor {P : Partitions} (E : P.Estimates) : P.FloorEstimates where
  R := E.R
  lo := E.lo
  hi := E.hi
  C₁ := E.C₁
  space := E.space
  size := E.size
  twist := E.twist
  floor := by
    obtain ⟨A, hA⟩ := Slope.magnetic E.good
    refine ⟨A, fun i => .of_forall fun N => ?_⟩
    obtain ⟨y, hy, h⟩ := hA (i * P.k) N
    exact ⟨y, hy, h.trans_eq (Slope.norm_FP E.good _ _ hy)⟩
  coupling := E.coupling
  rate := E.rate
  shift := E.shift
  sign := E.sign
  weak := E.weak

theorem Partitions.FloorEstimates.good {P : Partitions} (E : P.FloorEstimates) : P.model.GoodFloor where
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
  coupling := E.coupling
  rate := E.rate
  same i N := by
    change (fun β => partitionP (P.n (i + P.k) N) P.c β / partitionA (P.n (i + P.k) N) P.c β) = _
    rw [P.same]
    rfl
  shift := E.shift
  sign := E.sign

end Energy

/-- `CoreInputs` gives `FloorInputs`: the new list asks no more. -/
def CoreInputs.floor {Q : ∀ {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}, ArrayCore c p N β e → Prop} (I : CoreInputs Q) : FloorInputs Q :=
  ⟨I.P, I.even, I.estimates.floor, I.arrays⟩

/-- The root from the closed statement. The argument is that of `rootFromProducts`; the limits are used at the selected periods only. -/
theorem rootFromFloor_of (S : Energy.SelectionFloor) : RootFromFloor := by
  rintro pos ⟨I⟩
  obtain ⟨c, q, hc, hq, H, r, e, all⟩ := S I.P.model I.estimates.good
  have window : volume I.P.model.window ≠ 0 := by
    have h0 := I.estimates.C₁
    have h1 := I.estimates.space
    change volume (Icc (I.P.lo + I.P.C₁) (I.P.hi - I.P.C₁)) ≠ 0
    simp only [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  haveI : NeBot (ae (volume.restrict I.P.model.window)) := ae_neBot.2 fun h => window (Measure.restrict_eq_zero.1 h)
  obtain ⟨δ, ⟨hI, hA, he, s, hs, B, hB⟩, hT⟩ := (all.and (I.arrays c q hc hq)).exists
  obtain ⟨t, v, ht, hv, A, Q⟩ := hT s hs (fun m => H (s m) δ) (fun m => r (s m) δ) (fun m => e (s m) δ) B (fun m => (hA _).1) hB
  have hqs := (hq.comp (hs.comp hv)).tendsto_atTop
  have hct := (hc.comp ht).tendsto_atTop
  exact A.root pos Q (he.comp (hs.comp hv).tendsto_atTop) I.P.cutoff (fun m => I.P.period _) (I.P.periods.comp hqs)
    (I.P.cells.imp fun ℓ h => ⟨h.1, hqs.eventually h.2⟩) (fun m => (I.P.sites _).comp hct)
    (fun m => (I.estimates.weak _ δ (Ioo_subset_Icc_self hI)).comp hct) fun m => hct.eventually (I.even _)

end
end TargetReconstruction
