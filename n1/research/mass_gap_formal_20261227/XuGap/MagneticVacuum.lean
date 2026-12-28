import XuGap.MagneticFloor
import XuGap.MagneticGauge
import XuGap.ChargePolynomial

/-!
# Non-vanishing of the finite magnetic partition

This is the Haar integral of the one-sheet plaquette product
times a single Majorana polynomial for periodic spin. No removal
of a zero mode, restriction of the links, or determinant ratio.
-/

noncomputable section
open MeasureTheory
namespace XuGap

variable {n : ℕ} [NeZero n] {β : ℝ} {U : BoxGauge n}

def magneticPf (U : BoxGauge n) := chargePf (magneticOverlap U)

theorem magneticPf_real (U : BoxGauge n) :
    ((magneticPf U).re : ℂ) = magneticPf U :=
  chargePf_real (magneticOverlap_reality U)

theorem magneticPf_continuous : Continuous (magneticPf (n := n)) :=
  chargePf_continuous.comp magneticOverlap_continuous

theorem magneticPf_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) :
    magneticPf (gaugeChange g U) = magneticPf U := by
  have h := congrArg orientedPf (magneticMajorana_gauge g U)
  rw [orientedPf_congruence, fullGauge_det, mul_one] at h
  exact h

theorem magneticPf_nonneg (hn : Even n) (hU : U ∈ magneticRegion n β) :
    0 ≤ (magneticPf U).re :=
  chargePf_nonneg hn (magneticOverlap_charge U) (magneticOverlap_reality U)
    (magneticOverlap_bound hU)

theorem magneticPf_square (hn : Even n) (U : BoxGauge n) :
    magneticPf U ^ 2 = (magneticOverlap U).det :=
  chargePf_square hn (magneticOverlap_charge U)

theorem magneticPf_zero_iff (hn : Even n) (U : BoxGauge n) :
    (magneticPf U).re = 0 ↔ (magneticOverlap U).det = 0 := by
  rw [← magneticPf_square hn, ← magneticPf_real]
  simp

theorem magneticPf_flat_pos (hn : Even n) : 0 < (magneticPf (magneticBox n)).re :=
  lt_of_le_of_ne (magneticPf_nonneg hn (magneticRegion_flat (β := 0)))
    (Ne.symm (mt (magneticPf_zero_iff hn _).mp (magneticFlat_det n)))

def magneticVacuum (β : ℝ) (U : BoxGauge n) : ℝ :=
  magneticDensity β U * (magneticPf U).re

theorem magneticVacuum_continuous (β : ℝ) :
    Continuous (magneticVacuum (n := n) β) :=
  (magneticDensity_continuous β).mul (Complex.continuous_re.comp
    magneticPf_continuous)

theorem magneticVacuum_integrable (β : ℝ) :
    Integrable (magneticVacuum β) (boxHaar n) :=
  (magneticVacuum_continuous β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem magneticVacuum_nonneg (hn : Even n) (β : ℝ) (U : BoxGauge n) :
    0 ≤ magneticVacuum β U := by
  by_cases h : magneticDensity β U = 0
  · simp [magneticVacuum, h]
  exact mul_nonneg (magneticDensity_nonneg β U) (magneticPf_nonneg hn (magneticRegion_mem h))

theorem magneticVacuum_flat_pos (hn : Even n) (β : ℝ) :
    0 < magneticVacuum β (magneticBox n) :=
  mul_pos (magneticDensity_flat_pos β) (magneticPf_flat_pos hn)

theorem magneticVacuum_as_complex (β : ℝ) (U : BoxGauge n) :
    (magneticVacuum β U : ℂ) = (magneticDensity β U : ℂ) * magneticPf U := by
  rw [magneticVacuum, Complex.ofReal_mul, magneticPf_real]

def magneticPartition (n : ℕ) [NeZero n] (β : ℝ) : ℝ :=
  ∫ U, magneticVacuum β U ∂boxHaar n

theorem magneticPartition_pos (hn : Even n) (β : ℝ) :
    0 < magneticPartition n β :=
  integral_pos_of_integrable_nonneg_nonzero (x := magneticBox n) (magneticVacuum_continuous β)
    (magneticVacuum_integrable β) (magneticVacuum_nonneg hn β) (magneticVacuum_flat_pos hn β).ne'

theorem magneticPartition_complex (n : ℕ) [NeZero n] (β : ℝ) :
    (∫ U, (magneticDensity β U : ℂ) * magneticPf U ∂boxHaar n) =
      (magneticPartition n β : ℂ) := by
  simp only [← magneticVacuum_as_complex, magneticPartition, integral_complex_ofReal]

theorem magneticPartition_complex_ne (hn : Even n) (β : ℝ) :
    (magneticPartition n β : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (magneticPartition_pos hn β).ne'

end XuGap

#print axioms XuGap.magneticPf_real
#print axioms XuGap.magneticPf_continuous
#print axioms XuGap.magneticPf_gauge
#print axioms XuGap.magneticPf_nonneg
#print axioms XuGap.magneticPf_square
#print axioms XuGap.magneticPf_zero_iff
#print axioms XuGap.magneticPf_flat_pos
#print axioms XuGap.magneticVacuum_continuous
#print axioms XuGap.magneticVacuum_integrable
#print axioms XuGap.magneticVacuum_nonneg
#print axioms XuGap.magneticVacuum_flat_pos
#print axioms XuGap.magneticVacuum_as_complex
#print axioms XuGap.magneticPartition_pos
#print axioms XuGap.magneticPartition_complex
#print axioms XuGap.magneticPartition_complex_ne
