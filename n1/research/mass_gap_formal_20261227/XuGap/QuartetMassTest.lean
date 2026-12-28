import XuGap.OriginalPairBounds

/-!
# Scalar tests in original vacuum units

The unscaled Haar mass is strictly positive exactly when a single
admitted field has the pure four-mode property. Near-diagonal
concentration is a separate, integrated cost.
-/

noncomputable section
open Matrix Module Finset MeasureTheory
namespace XuGap

variable {n : ℕ} [NeZero n] (b : PairBoundary) (β : ℝ)

theorem PairBoundary.fourMass_nonneg (hn : Even n) : 0 ≤ b.fourMass n β :=
  b.link_nonneg β fun _ h => (h.four_unit hn).1

theorem PairBoundary.fourMass_pos_iff (hn : Even n) :
    0 < b.fourMass n β ↔ ∃ U : BoxGauge n, 0 < b.faceProduct β U ∧ pureQuartet (b.dirac U) := by
  have h₀ (U : BoxGauge n) : 0 ≤ b.weighted β fourDensity U := by
    by_cases hu : b.faceProduct β U = 0
    · rw [weighted, hu,zero_mul]
    exact mul_nonneg (b.gauge_nonneg β U) ((b.charged hu).four_unit hn).1
  constructor
  · intro h
    by_contra! he
    have hz : b.weighted β (fourDensity (n := n)) = 0 := by
      funext U
      by_cases hu : b.faceProduct β U = 0
      · rw [weighted, hu,zero_mul,Pi.zero_apply]
      have ht := (b.gauge_nonneg β U).lt_of_ne (Ne.symm hu)
      rw [weighted,(b.charged hu).four_off hn (he U ht),mul_zero,Pi.zero_apply]
    simp [fourMass,linkIntegral,hz] at h
  · rintro ⟨U,ha,hq⟩
    have he := ((b.charged ha.ne').four_iff hn).mpr hq
    exact integral_pos_of_integrable_nonneg_nonzero (x := U)
      (b.weighted_continuous β fourDensity_continuous)
      (b.weighted_integrable β fourDensity_continuous) h₀ (mul_pos ha he).ne'

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {f : I → BoxSite n → ℝ} {bad : I → Finset I}

def PairBoundary.scaledMass (n : ℕ) [NeZero n] (β r : ℝ) :=
  r^2 * b.fourMass n β / b.partition n β

theorem PairBoundary.scaled_bounds (hn : Even n) (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) (r : ℝ)
    {δ : ℝ} (hl : b.lostMass β bad f ≤ δ * b.fourMass n β) :
    let Q := outsidePairs bad (fun i j => b.pairMean β (r • f i) (r • f j))
    2*(1-δ) * b.scaledMass n β r ≤ Q ∧ Q ≤ 2 * b.scaledMass n β r := by
  obtain ⟨h₁,h₂⟩ := b.original_bounds β hn hf hs r
  refine ⟨le_trans ?_ h₁,le_trans h₂ ?_⟩
  · unfold scaledMass
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (b.partition_pos hn β).le
    have hu := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*r^2 by positivity)
    linarith only [hu]
  unfold scaledMass
  apply le_of_eq
  ring

end XuGap

#print axioms XuGap.PairBoundary.fourMass_nonneg
#print axioms XuGap.PairBoundary.fourMass_pos_iff
#print axioms XuGap.PairBoundary.scaled_bounds
