import TargetCenteredSusceptibility.Mass

/-! The shifted second moment as a combination of integrated raw moments. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassTarget
open Paper Matrix MeasureTheory Polynomial
open scoped BigOperators
noncomputable section
variable {N : ℕ+}

theorem shiftSquare (U : GaugeField (N*2)) :
    (1/2 : ℂ) • (shiftedMark U)^2 =
      (1/2 : ℂ) • (bareAddMark N)^2 -
        (6 * (Fintype.card (Lattice N) : ℂ)) • bareAddMark N +
        ((6 * (Fintype.card (Lattice N) : ℂ))^2/2) • (1 : Grassmann N) := by
  rw [shiftedMark_eq]
  simp only [pow_two, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul]
  module

/-- The expansion uses integrability of three explicit densities. -/
theorem nativeShiftExpansion (N : ℕ+) (β : ℝ) (c : SU2 → ℝ)
    (hz : vacuumZ N β c ≠ 0)
    (h0 : Integrable (nativeDensity β c (1 : Grassmann N)) (gaugeMeasure (N*2)))
    (h1 : Integrable (nativeDensity β c (bareAddMark N)) (gaugeMeasure (N*2)))
    (h2 : Integrable (nativeDensity β c ((1/2 : ℂ) • (bareAddMark N)^2))
      (gaugeMeasure (N*2))) :
    actualShiftSecond N β c = rawAddSecond N β c -
      (6*(Fintype.card (Lattice N) : ℂ))*rawAddFirst N β c +
      (6*(Fintype.card (Lattice N) : ℂ))^2/2 := by
  let k : ℂ := 6*(Fintype.card (Lattice N) : ℂ)
  let A := bareAddMark N
  have hi : latticeIntegral (N:=N) β c (fun U => (1/2 : ℂ) • (shiftedMark U)^2) =
    ∫ U, nativeDensity β c ((1/2 : ℂ) • A^2) U -
      k * nativeDensity β c A U + (k^2/2)*nativeDensity β c (1 : Grassmann N) U
      ∂gaugeMeasure (N*2) := by
    unfold latticeIntegral
    apply integral_congr_ae
    filter_upwards [] with U
    rw [shiftSquare]
    unfold nativeDensity A k actualD
    simp only [mul_add,mul_sub,mul_smul_comm,map_add,map_sub,map_smul,smul_eq_mul]
    ring
  have hZ0 : (∫ U, nativeDensity β c (1 : Grassmann N) U
      ∂gaugeMeasure (N*2)) = vacuumZ N β c := rfl
  change Integrable (nativeDensity β c A) (gaugeMeasure (N*2)) at h1
  change Integrable (nativeDensity β c ((1/2 : ℂ) • A^2))
    (gaugeMeasure (N*2)) at h2
  let f : GaugeField (N*2) → ℂ := nativeDensity β c ((1/2 : ℂ) • A^2)
  let g : GaugeField (N*2) → ℂ := fun U => k * nativeDensity β c A U
  let h : GaugeField (N*2) → ℂ := fun U => (k^2/2) * nativeDensity β c (1 : Grassmann N) U
  have hf : Integrable f (gaugeMeasure (N*2)) := h2
  have hg : Integrable g (gaugeMeasure (N*2)) := h1.const_mul k
  have hh : Integrable h (gaugeMeasure (N*2)) := h0.const_mul (k^2/2)
  change _ = ∫ U, (f-g) U + h U ∂gaugeMeasure (N*2) at hi
  rw [integral_add (hf.sub hg) hh] at hi
  change _ = (∫ U, f U - g U ∂gaugeMeasure (N*2)) + (∫ U, h U ∂gaugeMeasure (N*2)) at hi
  rw [integral_sub hf hg] at hi
  dsimp [f,g,h] at hi
  rw [integral_const_mul, integral_const_mul, hZ0] at hi
  have hInt1 : (∫ U, nativeDensity β c A U ∂gaugeMeasure (N*2)) =
      latticeIntegral (N:=N) β c (fun _ => A) := rfl
  have hInt2 : (∫ U, nativeDensity β c ((1/2 : ℂ) • A^2) U ∂gaugeMeasure (N*2)) =
      latticeIntegral (N:=N) β c (fun _ => (1/2 : ℂ) • A^2) := rfl
  rw [hInt1,hInt2] at hi
  unfold actualShiftSecond rawAddSecond rawAddFirst
  rw [hi]
  change ((_ - k * _ + (k^2/2) * vacuumZ N β c) / vacuumZ N β c) =
    _ - k * _ + k^2/2
  field_simp [hz]; ring

end
end DoubledMassTarget
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassTarget.shiftSquare
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.nativeShiftExpansion
