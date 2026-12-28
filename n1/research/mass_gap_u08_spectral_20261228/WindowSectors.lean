import XuGap.RegularSector

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Shrinking singular-value windows recover exactly the nullity sectors
-/

open MeasureTheory Filter Topology
variable (r : XuGap.ActualU1FiniteRegulator)
    {W : Family r} (w : FiniteReading r (weighted r W)) (h : radicalLaw r W)
    (q : XuGap.ActualU1FiniteSourceRequest r) (d : InDomain r q) (S : Set r.gaugeConfig)

include w d

theorem high_window_error (δ : ℝ) :
    ‖tupleIntegral r W (1-singularMark r δ) (occurrences q) [] S -
      tupleIntegral r W (1-kernelMark r) (occurrences q) [] S‖ ≤
      massIntegral r W (nearMark r (δ^2)) (occurrences q) [] S ∧
    ‖massIntegral r W (1-singularMark r δ) (occurrences q) [] S -
      massIntegral r W (1-kernelMark r) (occurrences q) [] S‖ ≤
      massIntegral r W (nearMark r (δ^2)) (occurrences q) [] S := by
  apply admitted_stability r w q d S (tupleBorel_complement r (singularMark_borel r δ))
    (miss_cap r _) (tupleBorel_complement r (kernelMark_borel r)) (miss_cap r _)
    (nearMark_borel r _) (hit_cap r _)
  intro U t
  simp only [Pi.sub_apply,sub_sub_sub_cancel_left,norm_sub_rev (kernelMark r U t)]
  exact window_kernel_error r δ U t

include h

theorem low_to_singular :
    Tendsto (fun δ => tupleIntegral r W (singularMark r δ) (occurrences q) [] S) (𝓝 0)
      (𝓝 (expectation r (weighted r W) q (fun _ => 1) (S ∩ (modeSector r 0)ᶜ))) := by
  rw [← kernel_integral r h]
  exact signed_window_limit r w q d S

theorem low_to_singular_mass :
    Tendsto (fun δ => massIntegral r W (singularMark r δ) (occurrences q) [] S) (𝓝 0)
      (𝓝 (∫ U in (S ∩ (modeSector r 0)ᶜ), multiVariation r W (occurrences q) [] U
        ∂linkMeasure r.geometry.n)) := by
  rw [← kernel_mass_integral r h]
  exact absolute_window_limit r w q d S

theorem high_to_regular :
    Tendsto (fun δ => tupleIntegral r W (1-singularMark r δ) (occurrences q) [] S) (𝓝 0)
      (𝓝 (expectation r (weighted r W) q (fun _ => 1) (S ∩ (modeSector r 0)))) := by
  rw [← regular_integral r h,tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (window_near_limit r w q d S) (fun _ => norm_nonneg _)
    (fun δ => (high_window_error r w q d S δ).1)

theorem high_to_regular_mass :
    Tendsto (fun δ => massIntegral r W (1-singularMark r δ) (occurrences q) [] S) (𝓝 0)
      (𝓝 (∫ U in (S ∩ (modeSector r 0)), multiVariation r W (occurrences q) [] U
        ∂linkMeasure r.geometry.n)) := by
  rw [← regular_mass_integral r h,tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (window_near_limit r w q d S) (fun _ => norm_nonneg _)
    (fun δ => (high_window_error r w q d S δ).2)

#print axioms XuGap.OriginalMeasure.Occupied.high_window_error
#print axioms XuGap.OriginalMeasure.Occupied.low_to_singular
#print axioms XuGap.OriginalMeasure.Occupied.low_to_singular_mass
#print axioms XuGap.OriginalMeasure.Occupied.high_to_regular
#print axioms XuGap.OriginalMeasure.Occupied.high_to_regular_mass

end XuGap.OriginalMeasure.Occupied
