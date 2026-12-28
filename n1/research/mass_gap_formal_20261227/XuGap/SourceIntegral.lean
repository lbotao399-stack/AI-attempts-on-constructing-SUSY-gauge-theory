import XuGap.PhysicalSource

/-!
# Normalized vacuum and source expectations

Insertions are taken before the gauge integral. The same strictly
positive number divides every coefficient. A separate scalar
observable permits arbitrary continuous link dependent prefactors.
-/

noncomputable section
open Matrix Equiv MeasureTheory
namespace XuGap

variable {L P : Type*} [Fintype L] [Fintype P] {n : ℕ} [NeZero n]

def sourceDensity (e : (L ⊕ P) ≃ MajoranaPairs n) (β : ℝ)
    (f : BoxGauge n → ℂ) (B : BoxGauge n → Matrix (Paired L) (FullSlot n) ℂ)
    (U : BoxGauge n) : ℂ :=
  (gaugeDensity β U : ℂ) * f U * orderedInsertion e (majoranaMatrix U 0) (B U)

def sourceMean (e : (L ⊕ P) ≃ MajoranaPairs n) (β : ℝ)
    (f : BoxGauge n → ℂ) (B : BoxGauge n → Matrix (Paired L) (FullSlot n) ℂ) : ℂ :=
  (∫ U, sourceDensity e β f B U ∂boxHaar n) / (majoranaPartition n β : ℂ)

theorem sourceDensity_continuous (e : (L ⊕ P) ≃ MajoranaPairs n) (β : ℝ)
    {f : BoxGauge n → ℂ} {B : BoxGauge n → Matrix (Paired L) (FullSlot n) ℂ}
    (hf : Continuous f) (hb : Continuous B) : Continuous (sourceDensity e β f B) :=
  (((Complex.continuous_ofReal.comp (gaugeDensity_continuous β)).mul hf)).mul
    (orderedInsertion_continuous e
      (continuous_slice_link majoranaMatrix majoranaMatrix_continuous 0) hb)

theorem sourceDensity_integrable (e : (L ⊕ P) ≃ MajoranaPairs n) (β : ℝ)
    {f : BoxGauge n → ℂ} {B : BoxGauge n → Matrix (Paired L) (FullSlot n) ℂ}
    (hf : Continuous f) (hb : Continuous B) :
    Integrable (sourceDensity e β f B) (boxHaar n) :=
  (sourceDensity_continuous e β hf hb).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem sourceMean_empty [IsEmpty L] (hn : Even n) (β : ℝ)
    (f : BoxGauge n → ℂ) (B : BoxGauge n → Matrix (Paired L) (FullSlot n) ℂ) :
    sourceMean (emptySum L (MajoranaPairs n)) β f B =
      ∫ U, f U ∂vacuumLaw n β := by
  rw [sourceMean, vacuumLaw_integral hn, ← integral_div]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro U
  change sourceDensity (emptySum L (MajoranaPairs n)) β f B U / (majoranaPartition n β : ℂ) =
    normalizedVacuum β U • f U
  rw [sourceDensity, orderedInsertion_vacuum, normalizedVacuum, Complex.real_smul,
    Complex.ofReal_div, vacuumDensity_as_complex, majoranaPf]
  ring

theorem sourceMean_unit [IsEmpty L] (hn : Even n) (β : ℝ)
    (B : BoxGauge n → Matrix (Paired L) (FullSlot n) ℂ) :
    sourceMean (emptySum L (MajoranaPairs n)) β (fun _ => 1) B = 1 := by
  haveI := vacuumLaw_probability hn β
  rw [sourceMean_empty hn]
  simp

theorem sourceMean_all (n : ℕ) [NeZero n] (β : ℝ) :
    sourceMean (sumEmpty (MajoranaPairs n) (Fin 0)) β (fun _ => 1) (fun _ => allCoordinates n) =
      (gaugePartition n β : ℂ) / (majoranaPartition n β : ℂ) := by
  simp only [sourceMean, sourceDensity, orderedInsertion_all, mul_one, integral_complex_ofReal,
    gaugePartition]

theorem sourceMean_all_ne_zero (hn : Even n) (β : ℝ) :
    sourceMean (sumEmpty (MajoranaPairs n) (Fin 0)) β (fun _ => 1)
      (fun _ => allCoordinates n) ≠ 0 := by
  rw [sourceMean_all]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (gaugePartition_pos n β).ne')
    (majoranaPartition_complex_ne hn β)

theorem sourceMean_gauge [DecidableEq L] [DecidableEq P]
    (e : (L ⊕ P) ≃ MajoranaPairs n) (β : ℝ) (g : BoxSite n → GaugeSU)
    (f : BoxGauge n → ℂ) (B : BoxGauge n → Matrix (Paired L) (FullSlot n) ℂ) :
    sourceMean e β f B = sourceMean e β (fun U => f (gaugeChange g U))
      (fun U => B (gaugeChange g U) * fullGauge g) := by
  have he (U : BoxGauge n) :
      orderedInsertion e (majoranaMatrix (gaugeChange g U) 0) (B (gaugeChange g U)) =
      orderedInsertion e (majoranaMatrix U 0) (B (gaugeChange g U) * fullGauge g) := by
    have h := orderedInsertion_gauge e g U 0 (B (gaugeChange g U) * fullGauge g)
    rw [Matrix.mul_assoc, fullGauge_transpose, unitary.mul_star_self_of_mem (fullGauge_unitary g),
      Matrix.mul_one] at h
    exact h
  rw [sourceMean, sourceMean, ← boxHaar_gauge g (sourceDensity e β f B)]
  simp only [sourceDensity, gaugeDensity_gauge, he]

end XuGap

#print axioms XuGap.sourceDensity_continuous
#print axioms XuGap.sourceDensity_integrable
#print axioms XuGap.sourceMean_empty
#print axioms XuGap.sourceMean_unit
#print axioms XuGap.sourceMean_all
#print axioms XuGap.sourceMean_all_ne_zero
#print axioms XuGap.sourceMean_gauge
