import XuGap.ForwardEnvelope
import XuGap.ForwardProject
import XuGap.ForwardEvent

/-!
# Iterated transfer from a fixed retained law

The seed measures are the pushforwards of a fixed complete positive
reading. The same suffix applies at every mass in the unit interval.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XuGap.Forward

variable {S X V T : Type} [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace V] [MeasurableSpace T]

variable (r : XuGap.ActualU1FiniteRegulator) (seed : ℝ → Measure X)
    (H : Law r.geometry.n S) (Y : Output r.geometry.n S) (p : S → V)

structure Factor : Prop where
  measurable : Measurable p
  finite : ∀ m, 0 ≤ m → m ≤ 1 → IsFiniteMeasure (seed m)
  carried : ∃ K : Measure X → Measure V, Suffix K ∧
    ∀ m, 0 ≤ m → m ≤ 1 → (envelope r H Y m).map p = K (seed m)

def retain (m : ℝ) : Measure V := (envelope r H Y m).map p

theorem first (hp : Measurable p) :
    Factor r (retain r H Y p) H Y p := by
  refine ⟨hp,?_,id,suffix_id V,fun _ _ _ => rfl⟩
  intro m hm hm'
  haveI := envelope_finite r H Y hm hm'
  unfold retain
  infer_instance

variable {r seed H Y p} (h : Factor r seed H Y p)
include h

theorem Factor.map {q : V → T} (hq : Measurable q) :
    Factor r seed H Y (q ∘ p) := by
  obtain ⟨K,hk,he⟩ := h.carried
  refine ⟨hq.comp h.measurable,h.finite,(fun μ => μ.map q) ∘ K,
    hk.follow (suffix_map hq),?_⟩
  intro m hm hm'
  rw [← Measure.map_map hq h.measurable,he m hm hm']
  rfl

theorem Factor.draw (ν : Measure T) [IsProbabilityMeasure ν] :
    Factor r seed (H.draw ν) (Y.read Prod.fst measurable_fst) (Prod.map p id) := by
  obtain ⟨K,hk,he⟩ := h.carried
  refine ⟨(h.measurable.comp measurable_fst).prodMk measurable_snd,h.finite,
    (fun μ => μ.prod ν) ∘ K,hk.follow (suffix_draw ν),?_⟩
  intro m hm hm'
  haveI : IsFiniteMeasure (H.μ.withDensity (fullDensity r H Y m)) :=
    envelope_finite r H Y hm hm'
  rw [Function.comp_apply,← he m hm hm']
  let a := fullDensity r H Y m
  change ((H.μ.prod ν).withDensity (fun z => a z.1)).map (Prod.map p id) =
    ((H.μ.withDensity a).map p).prod ν
  exact project_draw H.μ ν (p := p) (a := a) h.measurable (full_density_measurable r H Y m)

theorem Factor.transfer {m t ε : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : DualBound (seed m) (seed t) ε) :
    DualBound ((envelope r H Y m).map p) ((envelope r H Y t).map p) ε := by
  haveI := h.finite m hm hm'
  haveI := h.finite t ht ht'
  obtain ⟨K,hk,he⟩ := h.carried
  rw [he m hm hm',he t ht ht']
  exact hk.contract hs

#print axioms XuGap.Forward.Factor
#print axioms XuGap.Forward.retain
#print axioms XuGap.Forward.first
#print axioms XuGap.Forward.Factor.map
#print axioms XuGap.Forward.Factor.draw
#print axioms XuGap.Forward.Factor.transfer

end XuGap.Forward
