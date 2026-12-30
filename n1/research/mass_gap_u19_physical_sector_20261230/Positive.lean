import PhysicalSector.Orientation
import PhysicalSector.Entire

/-! Strict positivity at each finite geometry. There is no cutoff-independent
estimate on the size of the open set used in the integral. -/
noncomputable section
open MeasureTheory LatticeGap LatticeDag.Energy
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open Recon.Flux
namespace PhysicalSector

theorem magnetic_density (g : Geometry) (β : ℝ) (U : Config g.n) :
    0 ≤ ((Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U 0 1).re ∧
      ((Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U 0 1).im = 0 := by
  by_cases h : Magnetic.gaugeDensity β U = 0
  · simp [h]
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  refine ⟨mul_nonneg (density_nonneg β U) (fluxSign_of fluxUnitary fluxBilinear g β U h), ?_⟩
  rw [flux_empty, vac_im h, mul_zero]

theorem magnetic_positive (g : Geometry) (β : ℝ) :
    0 < (Magnetic.vacuum g.n β 0).re := by
  letI : IsProbabilityMeasure (linkMeasure g.n) := by unfold linkMeasure; infer_instance
  have haar : Measure.IsOpenPosMeasure (gaugeHaar : Measure SU2) :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := gaugeHaar) Set.univ isCompact_univ
      (by rw [XuGap.ActualSU2HaarU01.haar_univ]; norm_num)
  letI : ∀ _ : Link g.n, Measure.IsOpenPosMeasure gaugeHaar := fun _ => haar
  letI : Measure.IsOpenPosMeasure (linkMeasure g.n) := by
    unfold linkMeasure
    exact Measure.pi.isOpenPosMeasure _
  let F : Config g.n → ℂ := fun U => (Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U 0 1
  have c : Continuous F := (vacuum_continuous g.n β 0).2
  have i : Integrable F (linkMeasure g.n) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have p : 0 < (F (identityConfig g.n)).re := by
    unfold F
    rw [Complex.re_ofReal_mul]
    exact mul_pos (identity_flux_density β) (flux_flat_positive g)
  change 0 < Complex.reCLM (∫ U, F U ∂linkMeasure g.n)
  rw [← Complex.reCLM.integral_comp_comm i]
  exact integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp c)
    (Complex.reCLM.integrable_comp i) (fun U => (magnetic_density g β U).1) p.ne'

theorem magnetic_normalized (g : Geometry) (β : ℝ) :
    Magnetic.vacuum g.n β 0 ≠ 0 ∧ Magnetic.expect (n := g.n) β 0 (fun _ => 1) = 1 := by
  have p := magnetic_positive g β
  have h : Magnetic.vacuum g.n β 0 ≠ 0 := fun h => by simp [h] at p
  exact ⟨h, Magnetic.expect_one β 0 h⟩

theorem real_positive (g : Geometry) (β : ℝ) :
    0 < (zA g.n β).re ∧ 0 < (zP g.n β).re := by
  rw [zA_real, zP_real]
  exact ⟨XuGap.ActualU2EndpointBridge.original_massless_denominator_positive_of_flat_overlap_unit
    g β (XuGap.ActualU2FlatInvertibility.flat_overlap_unit g β), magnetic_positive g β⟩

theorem positive_family (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) :
    0 < ZA fam δ i N ∧ 0 < ZP fam δ i N :=
  ⟨(ZA_eq fam δ i N).1, magnetic_positive ((fam.tr δ).lattice i N) _⟩

#print axioms PhysicalSector.magnetic_density
#print axioms PhysicalSector.magnetic_positive
#print axioms PhysicalSector.magnetic_normalized
#print axioms PhysicalSector.real_positive
#print axioms PhysicalSector.positive_family
end PhysicalSector
