import Paper.Step03
import TargetUniformOrder.Carrier

/-! The unmodified numerator, actual normalization and a nonvanishing partition function from Step 3. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

open scoped ComplexOrder

abbrev Observable (N : ℕ+) := GaugeField (N*2) → Grassmann N

def numerator (β : ℝ) (c : SU2 → ℝ) (F : Observable N) (U : GaugeField (N*2)) : ℂ :=
  (wilsonWeight β c U : ℂ) *
    berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * F U)

theorem fine_integrable (β : ℝ) (hc : IsCutoff c) {F : Observable N} (hF : Tame F) :
    Integrable (numerator β c F) (gaugeMeasure (N*2)) :=
  (step03 (N := N)).2.2.2 β c hc F hF

theorem partition_ne (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    latticeIntegral (N := N) β c (fun _ => 1) ≠ 0 := by
  have h := ((step03 (N := N)).2.2.1 β c hc).2.1
  intro he
  rw [he,zero_div] at h
  exact (lt_irrefl _ h)

theorem expectation_one (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    expectation (N := N) β c (fun _ => 1) = 1 :=
  div_self (partition_ne N β hc)

theorem scale_expectation (β : ℝ) (c : SU2 → ℝ) (z : ℂ) (F : Observable N) :
    expectation (N := N) β c (fun U => z • F U) = z * expectation (N := N) β c F := by
  unfold expectation
  rw [← mul_div_assoc]
  congr 1
  change (∫ U, numerator β c (fun V => z • F V) U ∂gaugeMeasure (N*2)) =
    z * ∫ U, numerator β c F U ∂gaugeMeasure (N*2)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [numerator,mul_smul_comm,map_smul,smul_eq_mul]
  ring

end
end TargetReconstruction.UniformOrder
