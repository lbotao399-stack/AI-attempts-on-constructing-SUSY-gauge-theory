import D4Bridge.BandDiagonal
import D4Bridge.MeasuredMass

/-! One bounded mixture of measured probabilities on the intervals (0, 1/(n+1)]. Only diagonal counts on a dense family enter the integral. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : Ξ → JointSpectrum H) (u : Ξ → ℕ → H) (hd : ∀ᵐ t ∂ν, DenseRange (u t))
    (hc : ∀ n i : ℕ, Measurable fun t =>
      ‖(J t).cut ((n:ℝ)+1)⁻¹ (u t i)‖ ^ 2 - ‖(J t).cut 0 (u t i)‖ ^ 2)

def diagonalCost (n : ℕ) (t : Ξ) : ℝ≥0∞ :=
  probeMean fun i => min 1 (ENNReal.ofReal
    (‖(J t).cut ((n:ℝ)+1)⁻¹ (u t i)‖ ^ 2 - ‖(J t).cut 0 (u t i)‖ ^ 2))

def diagonalMass (ν : Measure Ξ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ t, diagonalCost J u n t ∂ν

include hc in
theorem diagonal_measurable (n : ℕ) : Measurable (diagonalCost J u n) :=
  Measurable.ennreal_tsum (fun i => measurable_const.mul
    (measurable_const.min (hc n i).ennreal_ofReal))

omit [MeasurableSpace Ξ] in
theorem diagonal_zero (n : ℕ) (t : Ξ) :
    diagonalCost J u n t = 0 ↔
      ∀ j, ‖(J t).cut ((n:ℝ)+1)⁻¹ (u t j)‖ ^ 2 = ‖(J t).cut 0 (u t j)‖ ^ 2 := by
  rw [diagonalCost,probeMean_zero]
  apply forall_congr'
  intro j
  have h (x : ℝ) (hx : 0 ≤ x) : min 1 (ENNReal.ofReal x) = 0 ↔ x = 0 := by
    rw [← nonpos_iff_eq_zero,min_le_iff]
    simpa using (show x ≤ 0 ↔ x = 0 from ⟨fun a => le_antisymm a hx,fun a => a.le⟩)
  rw [h,sub_eq_zero]
  rw [interval_square (by positivity)]
  exact sq_nonneg _

theorem diagonal_le (n : ℕ) :
    diagonalMass J u ν n ≤ ν (energySet J n)ᶜ := by
  refine le_trans (lintegral_mono ?_) (lintegral_indicator_one_le _)
  intro t
  by_cases ht : t ∈ (energySet J n)ᶜ
  · rw [Set.indicator_of_mem ht]
    exact probeMean_le _ (fun _ => min_le_left _ _)
  · rw [Set.indicator_of_not_mem ht]
    have hz : (J t).HP ((n:ℝ)+1)⁻¹ = 0 := not_not.mp ht
    apply le_of_eq
    apply (diagonal_zero J u n t).mpr
    intro j
    rw [(J t).cut_kernel (by positivity) (u t j) (by rw [hz];rfl)]

#print axioms XuGap.NativeSchwartz.diagonalCost
#print axioms XuGap.NativeSchwartz.diagonalMass
#print axioms XuGap.NativeSchwartz.diagonal_measurable
#print axioms XuGap.NativeSchwartz.diagonal_zero
#print axioms XuGap.NativeSchwartz.diagonal_le
end XuGap.NativeSchwartz
