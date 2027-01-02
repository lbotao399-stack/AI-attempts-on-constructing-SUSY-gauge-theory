import MassSecond
import MassRadius

/-! # Comparing the two normalized gauge densities

The overlap is the integral of the common part, with no absolute
continuity assumption in the massless direction. The two laws use
the same base gauge measure.
-/
namespace Paper.Occupied
open Polynomial MeasureTheory
noncomputable section

private theorem overlap_upper {p q a b c m : ℝ} (hp : 0 ≤ p) (h : p ≤ q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hs : p*(q-p) ≤ m^2*q*c) :
    min (p/a) (q/b) ≤ p/b + m^2*c/a := by
  rcases (hp.trans h).eq_or_lt with he | hq
  · rw [← he,zero_div]
    exact (min_le_right _ _).trans (by positivity)
  have ht := mul_le_mul_of_nonneg_right (min_le_right (p/a) (q/b)) hp
  have hu := mul_le_mul_of_nonneg_right (min_le_left (p/a) (q/b)) (sub_nonneg.mpr h)
  apply (mul_le_mul_iff_left₀ hq).mp
  calc
    _ = min (p/a) (q/b)*p + min (p/a) (q/b)*(q-p) := by ring
    _ ≤ q/b*p + p/a*(q-p) := add_le_add ht hu
    _ = p/b*q + p*(q-p)/a := by ring
    _ ≤ p/b*q + m^2*q*c/a := add_le_add le_rfl (div_le_div_of_nonneg_right hs ha.le)
    _ = _ := by ring

variable {N : ℕ+} (cut : Lattice N)

def massOverlap (μ : Measure (GaugeField (N*2))) (m : ℝ) : ℝ :=
  ∫ U, min (‖gluinoIntegral cut (fermionLinks U) 0 0‖ / massPartition cut μ 0)
    (‖gluinoIntegral cut (fermionLinks U) m 0‖ / massPartition cut μ m) ∂μ

theorem massValue_mono (U : GaugeField N) (hu : Regular U) {m : ℝ} (hm : 0 ≤ m) :
    ‖gluinoIntegral cut U 0 0‖ ≤ ‖gluinoIntegral cut U m 0‖ := by
  rw [massPoly_norm cut U hu le_rfl,massPoly_norm cut U hu hm,
    eval_eq_sum_range m,Finset.sum_range_succ',pow_zero,mul_one,coeff_zero_eq_eval_zero]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
    mul_nonneg (massPoly_nonneg cut _ hu _) (pow_nonneg hm _))

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem massPartition_ge_zero_mass {m : ℝ} (hm : 0 ≤ m) :
    massPartition cut μ 0 ≤ massPartition cut μ m :=
  integral_mono_ae (gluino_mass_integrable cut h 0).norm
    (gluino_mass_integrable cut h m).norm (h.mono fun _ hu => massValue_mono cut _ hu hm)

theorem massOverlap_integrable (m : ℝ) :
    Integrable (fun U => min (‖gluinoIntegral cut (fermionLinks U) 0 0‖ / massPartition cut μ 0)
      (‖gluinoIntegral cut (fermionLinks U) m 0‖ / massPartition cut μ m)) μ :=
  ((gluino_mass_integrable cut h 0).norm.div_const _).inf
    ((gluino_mass_integrable cut h m).norm.div_const _)

variable (h0 : 0 < massPartition cut μ 0)
include h0

theorem massOverlap_bounds {m : ℝ} (hm : 0 ≤ m) :
    massPartition cut μ 0 / massPartition cut μ m ≤ massOverlap cut μ m ∧
    massOverlap cut μ m ≤ massPartition cut μ 0 / massPartition cut μ m +
      m^2 * massCoeff cut μ 2 / massPartition cut μ 0 := by
  have hab := massPartition_ge_zero_mass cut h hm
  have hb := h0.trans_le hab
  have hi := (gluino_mass_integrable cut h 0).norm.div_const (massPartition cut μ m)
  have he : massPartition cut μ 0 / massPartition cut μ m =
      ∫ U, ‖gluinoIntegral cut (fermionLinks U) 0 0‖ / massPartition cut μ m ∂μ :=
    (integral_div _ _).symm
  rw [he,massOverlap]
  constructor
  · refine integral_mono_ae hi (massOverlap_integrable cut h m) ?_
    filter_upwards [h] with U hu
    exact le_min (div_le_div_of_nonneg_left (norm_nonneg _) h0 hab)
      (div_le_div_of_nonneg_right (massValue_mono cut _ hu hm) hb.le)
  have hj := ((massCoeff_integrable cut h 2).const_mul (m^2)).div_const (massPartition cut μ 0)
  rw [massCoeff,← integral_const_mul,← integral_div,← integral_add hi hj]
  refine integral_mono_ae (massOverlap_integrable cut h m) (hi.add hj) ?_
  filter_upwards [h] with U hu
  refine overlap_upper (norm_nonneg _) (massValue_mono cut _ hu hm) h0 hb
    (massPoly_nonneg cut _ hu 2) ?_
  rw [massPoly_norm cut _ hu le_rfl,massPoly_norm cut _ hu hm]
  exact massPoly_second cut _ hu hm

theorem massRatio_of_overlap {m η : ℝ} (hm : 0 ≤ m) (hη : 0 < η)
    (ho : η ≤ massOverlap cut μ m)
    (hs : 2*m^2*massCoeff cut μ 2 ≤ η*massPartition cut μ 0) :
    massPartition cut μ m / massPartition cut μ 0 ≤ 2/η := by
  have hb := h0.trans_le (massPartition_ge_zero_mass cut h hm)
  have ht : m^2 * massCoeff cut μ 2 / massPartition cut μ 0 ≤ η/2 :=
    (div_le_iff₀ h0).mpr (by linarith only [hs])
  have hu := ho.trans (massOverlap_bounds cut h h0 hm).2
  have hv : η/2 ≤ massPartition cut μ 0 / massPartition cut μ m := by linarith only [ht,hu]
  rw [div_le_div_iff₀ h0 hη]
  linarith only [(le_div_iff₀ hb).mp hv]

theorem massDisk_of_overlap {m η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (ho : η ≤ massOverlap cut μ m)
    (hs : 2*m^2*massCoeff cut μ 2 ≤ η*massPartition cut μ 0) :
    ∀ z : ℂ, 2 * ‖z‖ ≤ η*m → (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z ≠ 0 := by
  intro z hz
  refine mass_disk_of_ratio cut h h0 hm (massRatio_of_overlap cut h h0 hm.le hη ho hs) z ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hη,mul_comm m]
  exact hz

end
end Paper.Occupied
