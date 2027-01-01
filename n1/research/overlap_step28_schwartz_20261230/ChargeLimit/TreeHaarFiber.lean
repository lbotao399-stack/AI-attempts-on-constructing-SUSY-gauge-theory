import ChargeLimit.TreeHaarLaw

/-! A pointwise product parameterization of both conditional Haar measures. -/
noncomputable section
open Paper MeasureTheory Set
open scoped Topology Classical
namespace ChargeLimit.TreeHaar
open Whitney (Bit root node lo hi)
open Forest (Anchored Fixed Branch lift reduce top)
open Haar (Edge Links law)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {b : Bit}
variable {U W : GaugeField (N*2)} {V : GaugeField N}

variable {F : Links (Free N)}

variable {G : Links (Child N)}

abbrev Pairs (N : ℕ+) := Links (Free N) × Links (Child N)

abbrev pairLaw (N : ℕ+) := (law (Free N)).prod (law (Child N))

lemma aux_law (N : ℕ+) :
    MeasurePreserving (fun U : GaugeField (N*2) => (read U,frame U)) (gaugeMeasure (N*2))
      (pairLaw N) := by
  have h : MeasurePreserving Prod.snd ((gaugeMeasure N).prod (law (Free N))) (law (Free N)) :=
    measurePreserving_snd
  exact (h.prod (MeasurePreserving.id _)).comp (encode_law N)

def rebuild (V : GaugeField N) : Pairs N → GaugeField (N*2) :=
  decode ∘ (fun p : Pairs N => ((V,p.1),p.2))

lemma rebuild_cont (V : GaugeField N) : Continuous (rebuild V) :=
  by
    unfold rebuild
    have h : Continuous (fun p : Pairs N => ((V,p.1),p.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact (dec_cont N).comp h

theorem complete (U : GaugeField (N*2)) (V : GaugeField N) :
    rebuild V (read U,frame U) = Push.fill true U V := by
  have he : frame (Push.fill true U V) = frame U := by rw [frame,frame,lift_preserved]
  simp only [rebuild,Function.comp_apply,decode]
  rw [← conditional,← he,undo_frame]

lemma on_last (r : Bool) (V : GaugeField N) :
    Push.onFiber r V = Push.onFiber true V := by
  cases r
  · exact (Push.one_law V).symm
  · rfl

theorem on_fiber (r : Bool) (V : GaugeField N) :
    MeasurePreserving (rebuild V) (pairLaw N) (Push.onFiber r V) := by
  rw [on_last r V]
  refine Haar.descent (aux_law N) (rebuild_cont V).measurable ?_
  simp only [Function.comp_def,complete]
  exact ⟨(Push.section_cont true V).measurable,rfl⟩

theorem reduced_law (r : Bool) (V : GaugeField N) :
    (Push.onFiber r V).map reduce = (law (Free N)).map (fill V) := by
  rw [on_last r V,Push.onFiber,← (read_law N).map_eq,
    Measure.map_map (reduce_cont N).measurable (Push.section_cont true V).measurable,
    Measure.map_map (section_cont V).measurable (read_cont N).measurable]
  simp only [Function.comp_def,conditional]

end ChargeLimit.TreeHaar
