import PairedWords.ProductLaw

/-! Exact block-noise kernel of Density (3) and its full variation estimate for a shared predictor. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open XuGap.ActualU1GaugeAdmissionU01 TwistedVacuum
variable {n : ℕ} {β γ κ : ℝ}

def prices (Q U : Config n) (x : Site n) (μ : Fin 4) := noisePrice (U (x,μ) * (Q (x,μ))⁻¹)

theorem noise_formula (β κ : ℝ) (Q U : Config n) :
    noise (β*κ) Q U = ((noiseNormal (β*κ)) ^ (4 * Fintype.card (Site n)))⁻¹ *
      Real.exp (-β * linkCost κ (prices Q) U) := by
  unfold noise noiseLink kernelWeight linkCost
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,← Real.exp_sum,
    Fintype.card_prod,Fintype.card_fin,mul_comm (Fintype.card (Site n)),div_eq_inv_mul,
    ← Finset.mul_sum,Fintype.sum_prod_type]
  simp only [prices,neg_mul,mul_assoc]

theorem noise_tilt (β κ : ℝ) (Q : Config n) :
    Tilted (noise (β*κ) Q) (fun _ => 1) (linkCost κ (prices Q)) β := by
  refine ⟨((noiseNormal (β*κ)) ^ (4 * Fintype.card (Site n)))⁻¹,fun U => ?_⟩
  rw [noise_formula,mul_one]

theorem compare_draws (hk : 0 ≤ κ) (Q : Config n) (β γ : ℝ) :
    DrawPair (linkMeasure n) (noise (β*κ) Q) (noise (γ*κ) Q)
      (8 * κ * Fintype.card (Site n) * |β-γ|) := by
  refine ⟨noise_density _ _,noise_density _ _,?_⟩
  exact gauge_draw (noise_density _ _) (noise_density _ _) hk (fun _ _ _ => noise_bounds _)
    (noise_tilt _ _ _) (noise_tilt _ _ _)

theorem noise_variation (hk : 0 ≤ κ) (Q : Config n) (β γ : ℝ) :
    ∫ U, |noise (β*κ) Q U - noise (γ*κ) Q U| ∂linkMeasure n ≤
      8 * κ * Fintype.card (Site n) * |β-γ| :=
  (compare_draws hk Q β γ).distance

#print axioms PairedWords.prices
#print axioms PairedWords.noise_formula
#print axioms PairedWords.noise_tilt
#print axioms PairedWords.compare_draws
#print axioms PairedWords.noise_variation

end PairedWords
end
