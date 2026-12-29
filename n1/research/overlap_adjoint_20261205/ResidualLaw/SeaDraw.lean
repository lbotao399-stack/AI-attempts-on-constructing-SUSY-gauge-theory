import ResidualLaw.SeaFromPairs
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Start with actual product Haar. Every auxiliary Markov draw can
observe the history so far. Weighting the starting links by the
original massive density commutes with adding the draw. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace XuGap
open OriginalMeasure ActualFiniteSU2OverlapU01 PositiveHistory
set_option maxHeartbeats 2800000

structure SeaDraw (r : ActualU1FiniteRegulator) (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  links : Ω → r.gaugeConfig
  measurable : Measurable links
  original : Measure.map links law = linkMeasure r.geometry.n

variable {r : ActualU1FiniteRegulator} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (D : SeaDraw r Ω) (K : Kernel Ω Ξ) [IsMarkovKernel K]

def SeaDraw.start (r : ActualU1FiniteRegulator) : SeaDraw r r.gaugeConfig :=
  ⟨linkMeasure r.geometry.n,id,measurable_id,Measure.map_id⟩

theorem SeaDraw.probability : IsProbabilityMeasure D.law := by
  letI : IsProbabilityMeasure (linkMeasure r.geometry.n) := by unfold linkMeasure; infer_instance
  have h := congrArg (fun μ : Measure r.gaugeConfig => μ Set.univ) D.original
  dsimp only at h
  rw [Measure.map_apply D.measurable MeasurableSet.univ,Set.preimage_univ] at h
  exact ⟨h.trans (show linkMeasure r.geometry.n Set.univ = 1 from measure_univ)⟩

def SeaDraw.extend : SeaDraw r (Ω × Ξ) := by
  letI := D.probability
  refine ⟨D.law ⊗ₘ K,D.links ∘ Prod.fst,D.measurable.comp measurable_fst,?_⟩
  rw [← Measure.map_map D.measurable measurable_fst]
  change Measure.map D.links (D.law ⊗ₘ K).fst = _
  rw [Measure.fst_compProd,D.original]

theorem SeaDraw.weighted (m : ℝ) (hm : 0 < m) :
    IsProbabilityMeasure (sea r D.law D.links m) :=
  PositiveHistory.sea_probability r D.law D.links m D.measurable D.original hm

theorem SeaDraw.same_kernel (m : ℝ) (hm : 0 < m) :
    sea r (D.extend K).law (D.extend K).links m =
      (sea r D.law D.links m) ⊗ₘ K := by
  letI := D.probability
  letI := D.weighted m hm
  let f := fun ω => ENNReal.ofReal (historyWeight r D.links m ω)
  have hf : Measurable f :=
    (((mass_weight_continuous r m).measurable.comp D.measurable).div_const _).ennreal_ofReal
  have he : Measurable (f ∘ (Prod.fst : Ω × Ξ → Ω)) := hf.comp measurable_fst
  ext t ht
  rw [Measure.compProd_apply ht]
  change ((D.law ⊗ₘ K).withDensity (f ∘ Prod.fst)) t =
    ∫⁻ ω, K ω (Prod.mk ω ⁻¹' t) ∂D.law.withDensity f
  rw [withDensity_apply _ ht,← lintegral_indicator ht,Measure.lintegral_compProd (he.indicator ht),
    lintegral_withDensity_eq_lintegral_mul _ hf (Kernel.measurable_kernel_prodMk_left ht)]
  refine lintegral_congr fun ω => ?_
  have e : (fun x => t.indicator (f ∘ Prod.fst) (ω,x)) =
      (Prod.mk ω ⁻¹' t).indicator (fun _ => f ω) := rfl
  rw [e,lintegral_indicator (measurable_prodMk_left ht),setLIntegral_const]
  rfl

theorem SeaDraw.previous (m : ℝ) (hm : 0 < m) :
    (sea r (D.extend K).law (D.extend K).links m).fst =
      sea r D.law D.links m := by
  letI := D.weighted m hm
  rw [D.same_kernel K m hm,Measure.fst_compProd]

#print axioms XuGap.SeaDraw
#print axioms XuGap.SeaDraw.start
#print axioms XuGap.SeaDraw.probability
#print axioms XuGap.SeaDraw.extend
#print axioms XuGap.SeaDraw.weighted
#print axioms XuGap.SeaDraw.same_kernel
#print axioms XuGap.SeaDraw.previous
end XuGap
