import ThermalWords.LocalComparison

/-! The cutoff comparison reduces to the integral of a sum of local responses, without an assumed bound on the physical diagonal. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open XuGap.ActualU1SourceWellDefinedU01
variable {d k : ℕ} {x y : Site n} {V : Config n}
variable {δ : ℝ}

theorem local_error (hn : EvenBox n) (g : P ∈ Good n) (hd : 0 < δ) (h1 : δ ≤ 1)
    (hz : denominator (n:=n) β 0 ≠ 0)
    (hu : resolves β (δ*‖denominator (n:=n) β 0‖) u d P)
    (hb : ‖thermalMean β' u 0 P‖ ≤ B) (hc : ‖localInsertion β β' u d P‖ ≤ δ) :
    ‖linkRead β (sharpValue P 0) - denominator (n:=n) β 0 * thermalMean β' u 0 P‖ ≤
      (δ*(B+3))*‖denominator (n:=n) β 0‖ := by
  obtain ⟨a,b⟩ := near_resolution hn g β' (mul_pos hd (norm_pos_iff.mpr hz)) hu
  rw [local_integral hn g] at hc
  have h := three_errors (mul_div_cancel₀ _ (near_ne hn β β' u d)) a b hc
  have q := norm_le_norm_add_norm_sub (denominator (n:=n) β 0)
    (nearRead β β' u d (1 : Config n → Obs n))
  rw [norm_sub_rev] at q
  exact relative_cost h le_rfl le_rfl (q.trans (add_le_add le_rfl b)) le_rfl hb
    (norm_nonneg _) hd.le h1 (norm_nonneg _) (norm_nonneg _)

#print axioms ThermalWords.local_error

end ThermalWords
end
