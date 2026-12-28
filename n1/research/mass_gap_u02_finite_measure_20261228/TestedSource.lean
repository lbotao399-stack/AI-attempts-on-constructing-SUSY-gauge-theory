import XuGap.PhysicalDomain
import XuGap.FiniteFlags

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Scalar coefficients and mixed contacts on arbitrary measurable sectors
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator) (q : XuGap.ActualU1FiniteSourceRequest r)
  (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig)

def tested (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) :=
  ∫ U in S, c U * sourceDensity r q U ∂linkMeasure r.geometry.n

theorem tested_one : tested r q (fun _ => 1) S = contribution r q S := by
  simp [tested,contribution]

theorem tested_univ :
    tested r q (fun _ => 1) Set.univ = XuGap.actualU1SourceFunctional r q := by
  rw [tested_one,contribution,Measure.restrict_univ,source_integral]

theorem tested_empty :
    tested r (emptyRequest r) c Set.univ = ∫ U, c U ∂law r := by
  rw [tested,Measure.restrict_univ,vacuum_marginal,← integral_div]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  simp only [sourceDensity,emptyRequest,fieldWord_empty]
  ring

theorem tested_continuous (hq : InDomain r q) (hc : Covered r c) :
    Continuous (fun U => c U * sourceDensity r q U) := by
  obtain ⟨C,hC,e⟩ := hc
  have t : (fun U => c U * sourceDensity r q U) = (fun U => C U * sourceDensity r q U) := by
    funext U
    by_cases h : gaugeDensity r.beta U = 0
    · rw [source_zero_off r q U h,mul_zero,mul_zero]
    rw [e U h]
  rw [t]
  exact hC.mul (covered_continuous r q hq)

theorem tested_integrable (hq : InDomain r q) (hc : Covered r c) :
    IntegrableOn (fun U => c U * sourceDensity r q U) S (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  exact ((tested_continuous r q c hq hc).integrable_of_hasCompactSupport
    (μ := linkMeasure r.geometry.n) (HasCompactSupport.of_compactSpace _)).integrableOn

theorem covered_pair (f g : SourceRow r) (hf : Covered r f) (hg : Covered r g) :
    Covered r (fun U => eqDual r (g U) ⬝ᵥ f U) := by
  obtain ⟨F,hF,e⟩ := hf
  obtain ⟨G,hG,d⟩ := hg
  refine ⟨fun U => eqDual r (G U) ⬝ᵥ F U,?_,?_⟩
  · apply continuous_finset_sum
    intro j _
    apply Continuous.mul _ ((continuous_apply j).comp hF)
    unfold eqDual
    apply continuous_const.mul
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp hG).mul continuous_const
  · intro U ha
    simp only [e U ha,d U ha]

theorem covered_product (d : r.gaugeConfig → ℂ) (hc : Covered r c) (hd : Covered r d) :
    Covered r (fun U => c U * d U) := by
  obtain ⟨C,hC,e⟩ := hc
  obtain ⟨D,hD,g⟩ := hd
  exact ⟨_,hC.mul hD,fun U ha => congrArg₂ (· * ·) (e U ha) (g U ha)⟩

#print axioms XuGap.OriginalMeasure.tested_one
#print axioms XuGap.OriginalMeasure.tested_univ
#print axioms XuGap.OriginalMeasure.tested_empty
#print axioms XuGap.OriginalMeasure.tested_continuous
#print axioms XuGap.OriginalMeasure.tested_integrable
#print axioms XuGap.OriginalMeasure.covered_pair
#print axioms XuGap.OriginalMeasure.covered_product

end XuGap.OriginalMeasure
