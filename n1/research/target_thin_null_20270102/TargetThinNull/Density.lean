import TargetThinNull.Connected

/-! Use the opposite seam of the massless target. Tameness gives absolute integrability without a lower bound on the Pfaffian. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open MeasureTheory
variable {k : ℕ+} {c : SU2 → ℝ} {β₀ : ℝ}

abbrev Observable (k : ℕ+) := GaugeField (k * 2) → Grassmann k

def density (β₀ : ℝ) (c : SU2 → ℝ) (A : Observable k)
    (U : GaugeField (k*2)) : ℂ :=
  wilsonWeight β₀ c U * berezin (gaussian
    (onSpin chargeConj * overlap (fun _ => ((k.val/2 : ℕ) : ZMod k.val)) (fermionLinks U)) * A U)

theorem density_integrable (hc : IsCutoff c) (β₀ : ℝ)
    {A : Observable k} (h : Tame A) :
    Integrable (density β₀ c A) (gaugeMeasure (k*2)) :=
  (step03 (N := k)).2.2.2 β₀ c hc A h

theorem add (hc : IsCutoff c) (β₀ : ℝ) {A B : Observable k}
    (a : Tame A) (b : Tame B) :
    latticeIntegral β₀ c (A + B) = latticeIntegral β₀ c A + latticeIntegral β₀ c B := by
  change ∫ U, density β₀ c (A + B) U ∂gaugeMeasure (k*2) =
    (∫ U, density β₀ c A U ∂gaugeMeasure (k*2)) +
    (∫ U, density β₀ c B U ∂gaugeMeasure (k*2))
  rw [← integral_add (density_integrable hc β₀ a) (density_integrable hc β₀ b)]
  simp only [density,Pi.add_apply,mul_add,map_add]

theorem scale_raw (c : SU2 → ℝ) (β₀ : ℝ) (z : ℂ) (A : Observable k) :
    latticeIntegral β₀ c (z • A) = z * latticeIntegral β₀ c A := by
  change ∫ U, density β₀ c (z • A) U ∂gaugeMeasure (k*2) =
    z * ∫ U, density β₀ c A U ∂gaugeMeasure (k*2)
  rw [← integral_const_mul]
  simp only [density,Pi.smul_apply,mul_smul_comm,map_smul,smul_eq_mul,mul_left_comm z]

end
end TargetThinNull

#print axioms TargetThinNull.Observable
#print axioms TargetThinNull.density
#print axioms TargetThinNull.density_integrable
#print axioms TargetThinNull.add
#print axioms TargetThinNull.scale_raw
