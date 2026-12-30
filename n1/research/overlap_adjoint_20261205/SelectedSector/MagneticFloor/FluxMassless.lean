import SelectedSector.FluxVac

/-! The product Haar measure charges the neighbourhood on which
the continuous weighted magnetic integrand has positive real part.
Compare ActualU2DenominatorBridge for the antiperiodic measure. -/
noncomputable section
open Set Filter Topology MeasureTheory LatticeGap
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1AdjointAlgebraU01 ActualU2GaugeMass ActualU2APShiftPower
open LatticeDag.Periodic

open Recon.Flux

def fluxDensity (g : Geometry) (β : ℝ) (U : Config g.n) : ℝ :=
  ((Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1).re

theorem flux_law (g : Geometry) (β : ℝ) :
    Continuous (fluxDensity g β) ∧ Integrable (fluxDensity g β) (linkMeasure g.n) ∧
    (∀ U, 0 ≤ fluxDensity g β U) ∧
    (∫ U, fluxDensity g β U ∂linkMeasure g.n) = (Magnetic.vacuum g.n β 0).re := by
  letI : IsProbabilityMeasure (linkMeasure g.n) := by unfold linkMeasure; infer_instance
  let F : Config g.n→ℂ := fun U=>(Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1
  have hFc : Continuous F := LatticeDag.Periodic.berezin_continuous β 0 1
  have hFi : Integrable F (linkMeasure g.n) := hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  let f : Config g.n→ℝ := fun U=>(F U).re
  have hfc : Continuous f := Complex.continuous_re.comp hFc
  have hfi : Integrable f (linkMeasure g.n) := Complex.reCLM.integrable_comp hFi
  have hfn : 0≤f := by
    intro U
    change 0 ≤ (↑(Magnetic.gaugeDensity β U)*Magnetic.berezin U 0 1).re
    rw [Complex.re_ofReal_mul]
    rcases eq_or_ne (Magnetic.gaugeDensity β U) 0 with h0|h0
    · simp [h0]
    · exact mul_nonneg (density_nonneg β U) (fluxSign_of fluxUnitary fluxBilinear g β U h0)
  refine ⟨hfc,hfi,hfn,?_⟩
  exact Complex.reCLM.integral_comp_comm hFi

theorem flux_massless_pos (g : Geometry) (β : ℝ) : 0 < (Magnetic.vacuum g.n β 0).re := by
  letI : IsProbabilityMeasure (linkMeasure g.n) := by unfold linkMeasure; infer_instance
  have hhaar : Measure.IsOpenPosMeasure (gaugeHaar:Measure SU2) :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ:=gaugeHaar) Set.univ isCompact_univ
      (by rw [XuGap.ActualSU2HaarU01.haar_univ]; norm_num)
  letI : ∀ _ : Link g.n, Measure.IsOpenPosMeasure gaugeHaar := fun _=>hhaar
  letI : Measure.IsOpenPosMeasure (linkMeasure g.n) := by
    unfold linkMeasure
    exact Measure.pi.isOpenPosMeasure _
  obtain ⟨hfc,hfi,hfn,hI⟩ := flux_law g β
  have hf0 : fluxDensity g β (identityConfig g.n) ≠ 0 := by
    change ((Magnetic.gaugeDensity β (identityConfig g.n) : ℂ) *
      Magnetic.berezin (identityConfig g.n) 0 1).re ≠ 0
    rw [Complex.re_ofReal_mul]
    exact (mul_pos (flux_identity_density β) (flux_flat_pos g)).ne'
  rw [← hI]
  exact integral_pos_of_integrable_nonneg_nonzero hfc hfi hfn hf0

open LatticeDag.Energy

theorem ZP_positive (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) : 0 < ZP fam δ i N :=
  flux_massless_pos ((fam.tr δ).lattice i N) _

#print axioms XuGap.SelectedSector.fluxDensity
#print axioms XuGap.SelectedSector.flux_law
#print axioms XuGap.SelectedSector.flux_massless_pos
#print axioms XuGap.SelectedSector.ZP_positive
end XuGap.SelectedSector
