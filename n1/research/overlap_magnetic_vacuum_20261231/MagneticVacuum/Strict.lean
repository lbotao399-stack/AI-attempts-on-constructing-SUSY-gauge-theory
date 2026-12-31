import MagneticVacuum.Endpoint
import MagneticVacuum.Inverse

/-! The original P vacuum is strictly positive at every finite geometry. The Haar support step follows ActualU2DenominatorBridge. -/

noncomputable section
open Filter Topology MeasureTheory LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU2GaugeMass LatticeDag.Periodic
open scoped Matrix Matrix.L2OpNorm
namespace MagneticVacuum

open Recon.Flux LatticeDag.Exchange XuGap.ActualU1SourceWellDefinedU01

theorem empty_eq {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) : Magnetic.berezin U m 1 = vac U m := by
  rw [magnetic_eq]
  exact (berezinOf_mon _ []).trans (by unfold vac pfaffianOrdered; congr 1; funext j; exact j.elim0)

theorem reference_pos (g : Geometry) : 0 < (Magnetic.berezin (identityConfig g.n) 0 1).re := by
  let U := identityConfig g.n
  have h : Magnetic.gaugeDensity 0 U ≠ 0 := (gauge_pos 0).ne'
  refine lt_of_le_of_ne (fluxSign_of fluxUnitary fluxBilinear g 0 U h) fun hz => ?_
  rw [empty_eq] at hz
  exact vacuum_ne_of_unit g 0 U h (flat_overlap_unit g) (Complex.ext hz.symm (vac_im h 0))

def weight (g : Geometry) (β : ℝ) (U : Config g.n) : ℂ :=
  (Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U 0 1

theorem weight_nonneg (g : Geometry) (β : ℝ) (U : Config g.n) : 0 ≤ (weight g β U).re := by
  rw [weight, Complex.re_ofReal_mul]
  by_cases h : Magnetic.gaugeDensity β U = 0
  · simp [h]
  · exact mul_nonneg (density_nonneg β U) (fluxSign_of fluxUnitary fluxBilinear g β U h)

theorem vacuum_pos (g : Geometry) (β : ℝ) : 0 < (Magnetic.vacuum g.n β 0).re := by
  letI : IsProbabilityMeasure (linkMeasure g.n) := by unfold linkMeasure; infer_instance
  have hhaar : Measure.IsOpenPosMeasure (gaugeHaar : Measure SU2) :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := gaugeHaar) Set.univ isCompact_univ
      (by rw [XuGap.ActualSU2HaarU01.haar_univ]; norm_num)
  letI : ∀ _ : Link g.n, Measure.IsOpenPosMeasure gaugeHaar := fun _ => hhaar
  letI : Measure.IsOpenPosMeasure (linkMeasure g.n) := by
    unfold linkMeasure
    exact Measure.pi.isOpenPosMeasure _
  have hc : Continuous (weight g β) := LatticeDag.Periodic.berezin_continuous β 0 1
  have hi := hc.integrable_of_hasCompactSupport (μ := linkMeasure g.n)
    (HasCompactSupport.of_compactSpace (weight g β))
  have hpos : 0 < (weight g β (identityConfig g.n)).re := by
    rw [weight, Complex.re_ofReal_mul]
    exact mul_pos (gauge_pos β) (reference_pos g)
  change 0 < Complex.reCLM (∫ U, weight g β U ∂linkMeasure g.n)
  rw [← Complex.reCLM.integral_comp_comm hi]
  exact integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp hc)
    (Complex.reCLM.integrable_comp hi) (weight_nonneg g β) hpos.ne'

end MagneticVacuum

#print axioms MagneticVacuum.empty_eq
#print axioms MagneticVacuum.reference_pos
#print axioms MagneticVacuum.weight_nonneg
#print axioms MagneticVacuum.vacuum_pos
