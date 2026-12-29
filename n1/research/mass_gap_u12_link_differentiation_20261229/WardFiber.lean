import XuGap.WardLinkFlow
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integrating a derivative field over an unchanged compact coordinate
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace XuGap.Measured

variable {Ω V : Type} [TopologicalSpace Ω] [TopologicalSpace V] {T : LinkFlow Ω}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def LinkFlow.extend (T : LinkFlow Ω) (V : Type) [TopologicalSpace V] : LinkFlow (Ω × V) where
  move := fun t p => (T.move t p.1, p.2)
  zero := by intro p; simp only [T.zero]
  shift := by intro s t p; simp only [T.shift]
  path := fun p => (T.path p.1).prodMk continuous_const

theorem Along.first {f : Ω → E} {p : Ω × V}
    (h : Along T f p.1) : Along (T.extend V) (fun q => f q.1) p := by
  apply along_of_field (T := T.extend V) (x := p) (f := fun q => f q.1)
    (d := fun q : Ω × V => velocity T f q.1)
    (h.1.comp continuousAt_fst) (h.2.1.comp continuousAt_fst)
  exact (continuousAt_fst : ContinuousAt Prod.fst p).eventually h.2.2

theorem along_second {g : V → E} (h : Continuous g) (p : Ω × V) :
    Along (T.extend V) (fun q => g q.2) p :=
  along_of_field (d := fun _ => 0) (h.comp continuous_snd).continuousAt
    continuousAt_const (Eventually.of_forall fun z => hasDerivAt_const (0:ℝ) (g z.2))

variable [CompactSpace Ω] [T2Space Ω] [FirstCountableTopology Ω]
    [CompactSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    (μ : Measure V) [IsFiniteMeasure μ]

theorem fiber_continuous {f : Ω × V → ℝ} (h : Continuous f) :
    Continuous fun y => ∫ v, f (y,v) ∂μ := by
  have he := continuous_parametric_integral_of_continuous
    (μ := μ) (f := fun y v => f (y,v)) h isCompact_univ
  simpa only [MeasureTheory.setIntegral_univ] using he

theorem along_fiber {f : Ω × V → ℝ} (h : ∀ p, Along (T.extend V) f p) (x : Ω) :
    Along T (fun y => ∫ v, f (y,v) ∂μ) x := by
  let d := velocity (T.extend V) f
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun p => (h p).1
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun p => (h p).2.1
  apply along_of_field (d := fun y => ∫ v, d (y,v) ∂μ)
    (fiber_continuous μ hf).continuousAt (fiber_continuous μ hd).continuousAt
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hd.norm.continuousOn
  apply Eventually.of_forall
  intro y
  have hc (s : ℝ) : Continuous (fun v => f (T.move s y,v)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hdc : Continuous (fun v => d (T.move 0 y,v)) :=
    hd.comp (continuous_const.prodMk continuous_id)
  have hi := (hc 0).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s v => f (T.move s y,v)) (F' := fun s v => d (T.move s y,v))
    (x₀ := (0 : ℝ)) (bound := fun _ => C) (μ := μ) (show (0:ℝ) < 1 from zero_lt_one)
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable) hi hdc.aestronglyMeasurable
    (Eventually.of_forall fun v s _ => hC ⟨(T.move s y,v),Set.mem_univ _,rfl⟩)
    (integrable_const _) (Eventually.of_forall fun v s _ => along_time h s (y,v))).2
  simpa only [T.zero] using hh

#print axioms XuGap.Measured.LinkFlow.extend
#print axioms XuGap.Measured.Along.first
#print axioms XuGap.Measured.along_second
#print axioms XuGap.Measured.fiber_continuous
#print axioms XuGap.Measured.along_fiber

end XuGap.Measured
