import PairedWords.Draws

/-! A normalized conditional draw with four link costs in [0,2] per site. The base weight may vanish. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {p q : Ω → ℝ} {e : ℝ}
variable {V : Type} [Fintype V] {β γ κ : ℝ} {base : Ω → ℝ}

theorem Density.tilt_bound (hp : Density ν p) (hq : Density ν q)
    {cost : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ x, 0 ≤ cost x ∧ cost x ≤ B)
    (a : Tilted p base cost β) (b : Tilted q base cost γ) (x : Ω) :
    Likelihood (B * |β-γ|) (p x) (q x) := by
  refine hp.ratio hq (by positivity) (fun y z => ?_) x
  rw [tilted_cross a b]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (mul_nonneg (hq.pos y) (hp.pos z))
  have he : |cost z - cost y| ≤ B := abs_sub_le_iff.mpr
    ⟨by linarith [(hc z).2,(hc y).1],by linarith [(hc y).2,(hc z).1]⟩
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

def linkCost (κ : ℝ) (ρ : Ω → V → Fin 4 → ℝ) (x : Ω) :=
  κ * ∑ j, ∑ μ, ρ x j μ

theorem gauge_draw {ρ : Ω → V → Fin 4 → ℝ}
    (hp : Density ν p) (hq : Density ν q) (hk : 0 ≤ κ)
    (hr : ∀ x j μ, 0 ≤ ρ x j μ ∧ ρ x j μ ≤ 2)
    (a : Tilted p base (linkCost κ ρ) β) (b : Tilted q base (linkCost κ ρ) γ) (x : Ω) :
    Likelihood (8 * κ * Fintype.card V * |β-γ|) (p x) (q x) := by
  refine hp.tilt_bound hq (by positivity) ?_ a b x
  intro y
  refine ⟨mul_nonneg hk (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun μ _ => (hr y j μ).1),?_⟩
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun μ _ => (hr y j μ).2) hk).trans
  simp
  exact le_of_eq (by ring)

#print axioms PairedWords.Density.tilt_bound
#print axioms PairedWords.linkCost
#print axioms PairedWords.gauge_draw

end PairedWords
end
