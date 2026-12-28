import XuGap.OriginalProfileSum

/-!
# Two-sided Haar estimate and a necessary scalar supplier

The common scale and original denominator are retained. The discarded
neighbourhood enters only through an integrated maximum. The lower
bound is meaningful when the latter is strictly smaller than the
four-mode integral.
-/

noncomputable section
open Finset MeasureTheory
namespace XuGap

variable {n : ℕ} [NeZero n] (b : PairBoundary) (β : ℝ)
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {f : I → BoxSite n → ℝ} {bad : I → Finset I}

def PairBoundary.fourMass (n : ℕ) [NeZero n] (β : ℝ) :=
  b.linkIntegral β (fourDensity (n := n))

def PairBoundary.lostMass (β : ℝ) (bad : I → Finset I) (f : I → BoxSite n → ℝ) :=
  b.linkIntegral β (discardMax f bad)

theorem PairBoundary.mass_bounds (hn : Even n) (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) :
    2 * (b.fourMass n β - b.lostMass β bad f) ≤ b.linkIntegral β (retainedValue bad f) ∧
    b.linkIntegral β (retainedValue bad f) ≤ 2 * b.fourMass n β := by
  have hc := retainedValue_continuous bad f
  have ht : Continuous (fourDensity (n := n)) := fourDensity_continuous
  have hm := discardMax_continuous f bad
  unfold fourMass lostMass
  rw [← b.link_sub β ht hm, ← b.link_scale, ← b.link_scale]
  exact ⟨b.link_mono β (continuous_const.mul (ht.sub hm)) hc
      (fun _ h => (h.outside_range hn hf hs).1),
    b.link_mono β hc (continuous_const.mul ht) (fun _ h => (h.outside_range hn hf hs).2)⟩

theorem PairBoundary.original_bounds (hn : Even n) (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) (r : ℝ) :
    let Q := outsidePairs bad (fun i j => b.pairMean β (r • f i) (r • f j))
    2 * r^2 * (b.fourMass n β - b.lostMass β bad f) / b.partition n β ≤ Q ∧
    Q ≤ 2 * r^2 * b.fourMass n β / b.partition n β := by
  obtain ⟨h₁,h₂⟩ := b.mass_bounds β hn hf hs
  have h₀ := (b.partition_pos hn β).le
  dsimp only
  rw [b.retained_scale, mul_comm 2 (r^2), mul_assoc, mul_assoc (r^2) 2]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (sq_nonneg r)) h₀,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (sq_nonneg r)) h₀⟩

end XuGap

#print axioms XuGap.PairBoundary.mass_bounds
#print axioms XuGap.PairBoundary.original_bounds
