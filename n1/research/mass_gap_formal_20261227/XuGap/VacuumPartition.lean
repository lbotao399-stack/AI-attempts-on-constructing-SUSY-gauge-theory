import XuGap.PfaffianSign

/-!
# The full massless finite-volume partition

The base measure is product probability Haar, with the compact
plaquette weight and precisely one ordered Majorana polynomial.
The matrix can be singular. Its singular configurations stay in
the integration domain, including for later source insertions.
-/

noncomputable section
open MeasureTheory
namespace XuGap

variable {n : ℕ} [NeZero n]

def vacuumDensity (β : ℝ) (U : BoxGauge n) : ℝ :=
  gaugeDensity β U * (majoranaPf U 0).re

theorem vacuumDensity_continuous (β : ℝ) :
    Continuous (vacuumDensity (n := n) β) :=
  (gaugeDensity_continuous β).mul (Complex.continuous_re.comp
    (majoranaPf_link_continuous 0))

theorem vacuumDensity_integrable (β : ℝ) :
    Integrable (vacuumDensity β) (boxHaar n) :=
  (vacuumDensity_continuous β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem vacuumDensity_nonneg (hn : Even n) (β : ℝ) (U : BoxGauge n) :
    0 ≤ vacuumDensity β U := by
  by_cases h : gaugeDensity β U = 0
  · simp [vacuumDensity, h]
  exact mul_nonneg (gaugeDensity_nonneg β U) (majoranaPf_massless hn (gaugeRegion_mem h)).1

theorem vacuumDensity_one_pos (hn : Even n) (β : ℝ) :
    0 < vacuumDensity β (1 : BoxGauge n) :=
  mul_pos (gaugeDensity_one_pos β) (majoranaPf_free_pos hn)

theorem vacuumDensity_as_complex (β : ℝ) (U : BoxGauge n) :
    (vacuumDensity β U : ℂ) = (gaugeDensity β U : ℂ) * majoranaPf U 0 := by
  rw [vacuumDensity, Complex.ofReal_mul, majoranaPf_real]

def majoranaPartition (n : ℕ) [NeZero n] (β : ℝ) : ℝ :=
  ∫ U, vacuumDensity β U ∂boxHaar n

theorem majoranaPartition_pos (hn : Even n) (β : ℝ) :
    0 < majoranaPartition n β :=
  integral_pos_of_integrable_nonneg_nonzero (x := 1) (vacuumDensity_continuous β)
    (vacuumDensity_integrable β) (vacuumDensity_nonneg hn β) (vacuumDensity_one_pos hn β).ne'

theorem majoranaPartition_complex (n : ℕ) [NeZero n] (β : ℝ) :
    (∫ U, (gaugeDensity β U : ℂ) * majoranaPf U 0 ∂boxHaar n) =
      (majoranaPartition n β : ℂ) := by
  simp only [← vacuumDensity_as_complex, majoranaPartition, integral_complex_ofReal]

theorem majoranaPartition_complex_ne (hn : Even n) (β : ℝ) :
    (majoranaPartition n β : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (majoranaPartition_pos hn β).ne'

end XuGap

#print axioms XuGap.vacuumDensity_continuous
#print axioms XuGap.vacuumDensity_integrable
#print axioms XuGap.vacuumDensity_nonneg
#print axioms XuGap.vacuumDensity_one_pos
#print axioms XuGap.vacuumDensity_as_complex
#print axioms XuGap.majoranaPartition_pos
#print axioms XuGap.majoranaPartition_complex
#print axioms XuGap.majoranaPartition_complex_ne
