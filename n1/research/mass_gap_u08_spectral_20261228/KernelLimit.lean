import XuGap.KernelEvent

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The actual residual of shrinking the low window on the finite regulator
-/

open Filter Topology

variable (r : XuGap.ActualU1FiniteRegulator) {W : Family r} (w : FiniteReading r (weighted r W))
    (q : XuGap.ActualU1FiniteSourceRequest r) (d : InDomain r q) (S : Set r.gaugeConfig)

include w d

theorem window_error (δ : ℝ) :
    ‖tupleIntegral r W (singularMark r δ) (occurrences q) [] S -
      tupleIntegral r W (kernelMark r) (occurrences q) [] S‖ ≤
      massIntegral r W (nearMark r (δ^2)) (occurrences q) [] S ∧
    ‖massIntegral r W (singularMark r δ) (occurrences q) [] S -
      massIntegral r W (kernelMark r) (occurrences q) [] S‖ ≤
      massIntegral r W (nearMark r (δ^2)) (occurrences q) [] S :=
  admitted_stability r w q d S (singularMark_borel r δ) (hit_cap r _)
    (kernelMark_borel r) (hit_cap r _) (nearMark_borel r _) (hit_cap r _)
    (window_kernel_error r δ)

theorem window_near_limit :
    Tendsto (fun δ : ℝ => massIntegral r W (nearMark r (δ^2)) (occurrences q) [] S)
      (𝓝 0) (𝓝 0) := by
  have a : Tendsto (fun δ : ℝ => δ^2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).pow 2
  exact (admitted_near_limit r w q d S).comp a

theorem signed_window_limit :
    Tendsto (fun δ => tupleIntegral r W (singularMark r δ) (occurrences q) [] S) (𝓝 0)
      (𝓝 (tupleIntegral r W (kernelMark r) (occurrences q) [] S)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (window_near_limit r w q d S) (fun _ => norm_nonneg _)
    (fun δ => (window_error r w q d S δ).1)

theorem absolute_window_limit :
    Tendsto (fun δ => massIntegral r W (singularMark r δ) (occurrences q) [] S) (𝓝 0)
      (𝓝 (massIntegral r W (kernelMark r) (occurrences q) [] S)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (window_near_limit r w q d S) (fun _ => norm_nonneg _)
    (fun δ => (window_error r w q d S δ).2)

#print axioms XuGap.OriginalMeasure.Occupied.window_error
#print axioms XuGap.OriginalMeasure.Occupied.window_near_limit
#print axioms XuGap.OriginalMeasure.Occupied.signed_window_limit
#print axioms XuGap.OriginalMeasure.Occupied.absolute_window_limit

end XuGap.OriginalMeasure.Occupied
