import RealSlopes.Second

/-! Strict real midpoint inequality for the actual magnetic integral at every allowed lattice size. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeGap LatticeDag

namespace RealSlopes

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass MagneticVacuum
open LatticeDag.Periodic
open scoped Matrix

theorem integrable_re (g : Geometry) (β : ℝ) :
    Integrable (fun U => (weight g β U).re) (linkMeasure g.n) ∧
    ∫ U, (weight g β U).re ∂linkMeasure g.n = (Magnetic.vacuum g.n β 0).re := by
  letI : IsProbabilityMeasure (linkMeasure g.n) := by unfold linkMeasure; infer_instance
  have hc : Continuous (weight g β) := LatticeDag.Periodic.berezin_continuous β 0 1
  have hi := hc.integrable_of_hasCompactSupport (μ := linkMeasure g.n)
    (HasCompactSupport.of_compactSpace (weight g β))
  exact ⟨Complex.reCLM.integrable_comp hi, Complex.reCLM.integral_comp_comm hi⟩

theorem strict_midpoint (g : Geometry) (β : ℝ) {h : ℝ} (hh : 0 < h) :
    2 * (Magnetic.vacuum g.n β 0).re <
      (Magnetic.vacuum g.n (β+h) 0).re + (Magnetic.vacuum g.n (β-h) 0).re := by
  letI : IsProbabilityMeasure (linkMeasure g.n) := by unfold linkMeasure; infer_instance
  have hhaar : Measure.IsOpenPosMeasure (gaugeHaar : Measure SU2) :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := gaugeHaar) Set.univ isCompact_univ
      (by rw [XuGap.ActualSU2HaarU01.haar_univ]; norm_num)
  letI : ∀ _ : Link g.n, Measure.IsOpenPosMeasure gaugeHaar := fun _ => hhaar
  letI : Measure.IsOpenPosMeasure (linkMeasure g.n) := by
    unfold linkMeasure
    exact Measure.pi.isOpenPosMeasure _
  have hc (b : ℝ) : Continuous (fun U => (weight g b U).re) :=
    Complex.continuous_re.comp (show Continuous (weight g b) from
      LatticeDag.Periodic.berezin_continuous b 0 1)
  have hd : Continuous (increment g β h) :=
    ((hc _).add (hc _)).sub (continuous_const.mul (hc _))
  obtain ⟨i₁,e₁⟩ := integrable_re g (β+h)
  obtain ⟨i₂,e₂⟩ := integrable_re g (β-h)
  obtain ⟨i₀,e₀⟩ := integrable_re g β
  have pos := integral_pos_of_integrable_nonneg_nonzero hd
    ((i₁.add i₂).sub (i₀.const_mul 2)) (increment_nn g β h) (increment_pos g β hh).ne'
  unfold increment at pos
  have ia : Integrable (fun U => (weight g (β+h) U).re + (weight g (β-h) U).re)
      (linkMeasure g.n) := i₁.add i₂
  rw [integral_sub ia (i₀.const_mul 2), integral_add i₁ i₂,
      integral_const_mul, e₁, e₂, e₀] at pos
  exact sub_pos.mp pos

theorem different (g : Geometry) (β : ℝ) :
    ∃ t : ℝ, t ≠ β ∧ Magnetic.vacuum g.n t 0 ≠ Magnetic.vacuum g.n β 0 := by
  by_contra! e
  have h := strict_midpoint g β one_pos
  rw [e _ (by linarith : β + 1 ≠ β), e _ (by linarith : β - 1 ≠ β)] at h
  linarith

end RealSlopes

#print axioms RealSlopes.integrable_re
#print axioms RealSlopes.strict_midpoint
#print axioms RealSlopes.different
