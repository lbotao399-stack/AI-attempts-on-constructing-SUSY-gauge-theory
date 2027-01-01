import TargetBareClover.Vacuum

/-! Exact scalar insertions in the original unnormalised integral and the positively oriented quotient. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open MeasureTheory Filter
open scoped ComplexOrder Topology
variable {n : ℕ+} (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)

theorem scalar (f : GaugeField (n*2) → ℂ) :
    latticeIntegral (N:=n) β c (fun U => f U • (1 : Grassmann n)) =
    functional (wilsonFamily n β hc) (opposite n) 0 0 f * massIntegral n := by
  unfold latticeIntegral functional
  rw [← integral_mul_const]
  apply integral_congr_ae
  apply ae_of_all
  intro U
  by_cases h : (wilsonFamily n β hc).density U = 0
  · have a : wilsonWeight β c U = 0 := h
    simp [h,a]
  have e := gluino_berezin (opposite n) (fermionLinks U)
    ((wilsonFamily n β hc).regular U h) 0
  rw [massless] at e
  change (wilsonWeight β c U : ℂ) * berezin (gaussian
    (onSpin chargeConj * overlap (opposite n) (fermionLinks U)) * (f U • (1 : Grassmann n))) =
    (wilsonWeight β c U : ℂ) * f U * gluinoIntegral (opposite n) (fermionLinks U) 0 0 *
    massIntegral n
  rw [mul_smul_comm,mul_one,map_smul,smul_eq_mul,e]
  ring

theorem normalized (f : GaugeField (n*2) → ℂ) :
    expectation (N:=n) β c (fun U => f U • (1 : Grassmann n)) =
    functional (wilsonFamily n β hc) (opposite n) 0 0 f /
      functional (wilsonFamily n β hc) (opposite n) 0 0 (fun _ => 1) := by
  rw [expectation,scalar β hc,partition_function β hc,mul_div_mul_right _ _ mass_ne]

variable (w : Weight n) (cut : Lattice n)

theorem tested_positive (f : GaugeField (n*2) → ℝ) (h : Continuous f) (nn : ∀ U, 0 ≤ f U)
    (visit : ∀ S ∈ 𝓝 (trivialField (n*2)), ∃ U ∈ S, 0 < f U) :
    0 < functional w cut 0 0 (fun U => f U) := by
  obtain ⟨hi,eq⟩ := against w cut f h
  rw [eq]
  refine Complex.lt_def.mpr ⟨?_,rfl⟩
  simp only [Complex.zero_re,Complex.ofReal_re]
  rw [integral_pos_iff_support_of_nonneg
    (fun U => mul_nonneg (density_nn w cut U) (nn U)) hi]
  obtain ⟨S,hS,ho,ht⟩ := mem_nhds_iff.mp (near_free w cut)
  obtain ⟨U,hU,hu⟩ := visit S (ho.mem_nhds ht)
  refine Measure.measure_pos_of_mem_nhds (gaugeMeasure (n*2)) (x:=U) ?_
  filter_upwards [ho.mem_nhds hU,h.continuousAt.eventually (lt_mem_nhds hu)] with V hV hv
  exact (mul_pos (hS hV) hv).ne'

include hc in
theorem normalized_positive (f : GaugeField (n*2) → ℝ) (h : Continuous f)
    (nn : ∀ U, 0 ≤ f U)
    (visit : ∀ S ∈ 𝓝 (trivialField (n*2)), ∃ U ∈ S, 0 < f U) :
    0 < expectation (N:=n) β c (fun U => (f U : ℂ) • (1 : Grassmann n)) := by
  rw [normalized β hc]
  exact div_pos (tested_positive _ _ f h nn visit) (finite_functional _ _).2.2.2.1

end
end TargetBareClover

#print axioms TargetBareClover.scalar
#print axioms TargetBareClover.normalized
#print axioms TargetBareClover.tested_positive
#print axioms TargetBareClover.normalized_positive
