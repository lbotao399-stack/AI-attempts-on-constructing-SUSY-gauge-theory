import ConeMap

/-! # The exact fourth power in the direction estimate -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


open Metric
open scoped ENNReal

variable {w u : Momentum} {s : ℝ}

theorem cone_prob : IsProbabilityMeasure cone_law := by
  constructor
  rw [cone_law,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne

abbrev cone_interval := (volume : Measure ℝ).restrict (Ioc 0 1)

theorem cone_quasi (hw : ‖w‖ = 1) :
    Measure.QuasiMeasurePreserving (fun x : ℝ × Momentum => cone_direction w x.1 x.2)
      (cone_interval.prod cone_law) direction_law := by
  letI := cone_prob
  refine ⟨cone_joint w, Measure.AbsolutelyContinuous.mk ?_⟩
  intro U hU hu
  rw [Measure.map_apply (cone_joint w) hU,Measure.prod_apply ((cone_joint w) hU)]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := 0) (b := 1))] with s hs
  change cone_law (cone_direction w s ⁻¹' U) = 0
  rw [← Measure.map_apply (cone_measurable w s) hU]
  exact Measure.absolutelyContinuous_of_le_smul (cone_map hw hs) hu

theorem cone_ae (hw : ‖w‖ = 1) {p : Momentum → Prop}
    (h : ∀ᵐ x ∂direction_law, p x) :
    ∀ᵐ u ∂cone_law, ∀ᵐ s ∂cone_interval, p (cone_direction w s u) := by
  letI := cone_prob
  have m : Measure.QuasiMeasurePreserving Prod.swap (cone_law.prod cone_interval)
      (cone_interval.prod cone_law) := Measure.measurePreserving_swap.quasiMeasurePreserving
  exact Measure.ae_ae_of_ae_prod (((cone_quasi hw).comp m).ae h)

def cone_weight (w : Momentum) (r : Momentum → ℝ) (x : ℝ × Momentum) :=
  x.1^4 * r (cone_direction w x.1 x.2)

set_option maxHeartbeats 260000 in
theorem cone_slice (hw : ‖w‖ = 1) (hs : s ∈ Ioc (0:ℝ) 1)
    {r : Momentum → ℝ} (h : Integrable r direction_law)
    (a : ∀ᵐ u ∂direction_law, 0 ≤ r u) :
    Integrable (fun u => cone_weight w r (s,u)) cone_law ∧
    (∫ u, ‖cone_weight w r (s,u)‖ ∂cone_law) ≤ ∫ u, r u ∂direction_law := by
  let c := ENNReal.ofReal ((s^4)⁻¹)
  have hc : Integrable r (c • direction_law) := h.smul_measure ENNReal.ofReal_ne_top
  have hp := cone_map hw hs
  have hi := hc.mono_measure hp
  have p := Measure.ae_smul_measure a c
  have q : ∀ᵐ u ∂cone_law, 0 ≤ r (cone_direction w s u) :=
    ae_of_ae_map (p := fun x => 0 ≤ r x) (cone_measurable w s).aemeasurable ((ae_mono hp) p)
  refine ⟨(hi.comp_measurable (cone_measurable w s)).const_mul (s^4),?_⟩
  have z : (∫ u, ‖cone_weight w r (s,u)‖ ∂cone_law) =
      s^4 * ∫ x, r x ∂cone_law.map (cone_direction w s) := by
    rw [integral_map (cone_measurable w s).aemeasurable hi.aestronglyMeasurable,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [q] with u hu
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs.1.le 4) hu)
  rw [z]
  refine (mul_le_mul_of_nonneg_left (integral_mono_measure (f := r) hp p hc)
    (pow_nonneg hs.1.le 4)).trans_eq ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr (pow_pos hs.1 _)).le,
    smul_eq_mul,mul_inv_cancel_left₀ (pow_ne_zero _ hs.1.ne')]

#print axioms XuGap.EnergyUnits.cone_prob
#print axioms XuGap.EnergyUnits.cone_quasi
#print axioms XuGap.EnergyUnits.cone_ae
#print axioms XuGap.EnergyUnits.cone_slice

end EnergyUnits
end XuGap
