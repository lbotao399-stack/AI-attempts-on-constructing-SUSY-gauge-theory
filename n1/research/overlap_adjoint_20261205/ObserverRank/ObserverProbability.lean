import ObserverConcentration

/-! Actual positive-sea bound for every fixed rank cap. Both costs on
the right, other than the deleted tail, involve only unfiltered readings. -/

noncomputable section
open Finset MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.PositiveHistory
open scoped ComplexConjugate
namespace XuGap.ObserverRank
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (r : ℕ) (s : ActualU1ResidualStage) (μ : Measure Ω)
    (links : Ω → s.reference.gaugeConfig) (f g : Ω → ι → s.reference.slots → ℂ)
    (κ δ : ℝ)

theorem concentration (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure s.reference.geometry.n)
    (hr : 0 < s.rho) (ha : MeasurableSet (rankEvent r s links κ δ))
    (m : ℂ) (w p : Ω → ι → ι → ℂ)
    (hs : Integrable (signed s links f g) (sea s.reference μ links s.mass))
    (hm : (∫ ω, signed s links f g ω ∂sea s.reference μ links s.mass) = m)
    (h2 : Integrable (fun ω => ‖signed s links f g ω‖^2) (sea s.reference μ links s.mass))
    (hv : Integrable (fun ω => ‖signed s links f g ω-m‖^2) (sea s.reference μ links s.mass))
    (hw : Integrable (fun ω => ∑ i, ∑ j, w ω i j) (sea s.reference μ links s.mass))
    (hi : Integrable (fun ω => ∑ i, ∑ j, (p ω i j).re) (sea s.reference μ links s.mass))
    (he : Integrable (remainder s links f g κ ((s.reference.spacing*δ)^2))
      (sea s.reference μ links s.mass))
    (hc : ∀ ω i j, 2*‖w ω i j-rawPair (links ω) s.mass (f ω i) (g ω i) *
        conj (rawPair (links ω) s.mass (f ω j) (g ω j))‖ ≤ (p ω i j).re+(p ω j i).re)
    (hq : ∀ ω i j, ‖rawPair (links ω) s.mass (f ω i) (g ω j)‖^2 ≤ (p ω i j).re) :
    (1-(sea s.reference μ links s.mass).real (rankEvent r s links κ δ))*(‖m‖^2/2) ≤
      ‖(∫ ω, ∑ i, ∑ j, w ω i j ∂sea s.reference μ links s.mass) - m*conj m‖ +
      ((r:ℝ)+2)*(∫ ω, ∑ i, ∑ j, (p ω i j).re ∂sea s.reference μ links s.mass) +
      ‖m‖*(∫ ω, remainder s links f g κ ((s.reference.spacing*δ)^2) ω
        ∂sea s.reference μ links s.mass) := by
  let ν := sea s.reference μ links s.mass
  letI := stage_probability s μ links hl hp hr
  let P := fun ω => ∑ i, ∑ j, (p ω i j).re
  let E := remainder s links f g κ ((s.reference.spacing*δ)^2)
  have hP (ω) : quadratic s links f g ω ≤ P ω := by
    rw [observable_square,sum_comm]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => hq ω i j
  have hp' (ω) : 0 ≤ P ω := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    (sq_nonneg _).trans (hq ω _ _)
  have he' (ω) : 0 ≤ E ω := sum_nonneg fun _ _ => norm_nonneg _
  have ht := small_rank_mean ν (rankEvent r s links κ δ) (signed s links f g)
    m r P E ha (by positivity) hi he hv hp' he' (fun ω hω u hu =>
      (low_rank_local r s links f g κ δ ω hω u hu).trans (add_le_add (hP ω) le_rfl))
  have hvar := four_slot_variance ν
    (fun ω i => rawPair (links ω) s.mass (f ω i) (g ω i)) w
    (fun ω i j => (p ω i j).re) m hs hm h2 hw hi hc
  refine ht.trans ?_
  refine (add_le_add (add_le_add hvar le_rfl) le_rfl).trans ?_
  unfold P E ν
  apply le_of_eq
  ring

#print axioms XuGap.ObserverRank.concentration

end XuGap.ObserverRank
