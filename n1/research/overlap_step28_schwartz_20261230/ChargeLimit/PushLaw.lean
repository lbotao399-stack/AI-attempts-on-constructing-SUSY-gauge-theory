import ChargeLimit.PushFlow

/-! At every coarse field V, changing spectator from the last link S to
V S⁻¹ leaves the entire probability law of the reconstructed field unchanged. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

theorem exchange (H : GaugeField (N*2)) (V S : GaugeField N) :
    fill true (Haar.put (slot false N) H (V * S⁻¹)) V =
      fill false (Haar.put (slot true N) H S) V := by
  apply unique
  · exact links false _ _
  intro l hl
  by_cases hp : l ∈ range (slot false N)
  · obtain ⟨e,rfl⟩ := hp
    rw [Haar.put_at]
    change fill false _ V (spot false e) = _
    rw [first]
    change V e * (Haar.put (slot true N) H S (slot true N e))⁻¹ = _
    rw [Haar.put_at]
    rfl
  rw [away _ _ _ _ hp,Haar.put_away _ _ _ hl,Haar.put_away _ _ _ hp]

def onFiber (r : Bool) (V : GaugeField N) :=
  (gaugeMeasure (N*2)).map fun H => fill r H V

lemma same_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {a b : X → Y} {f g : Y → Z}
    (ha : MeasurePreserving a μ ν) (hb : MeasurePreserving b μ ν)
    (hf : Measurable f) (hg : Measurable g) (h : ∀ x, f (a x) = g (b x)) :
    ν.map f = ν.map g := by
  calc
    _ = (μ.map a).map f := by rw [ha.map_eq]
    _ = (μ.map b).map g := by
      rw [Measure.map_map hf ha.measurable,Measure.map_map hg hb.measurable,
        show f ∘ a = g ∘ b from funext h]
    _ = ν.map g := by rw [hb.map_eq]

theorem one_law (V : GaugeField N) : onFiber true V = onFiber false V := by
  have hi : MeasurePreserving (fun S : GaugeField N => V * S⁻¹) (gaugeMeasure N)
      (gaugeMeasure N) := (Haar.left V).comp (mirror_haar true)
  have t := (MeasurePreserving.id (gaugeMeasure (N*2))).prod hi
  exact same_map ((Haar.put_law (slot false N)).comp t) (Haar.put_law (slot true N))
    (section_cont true V).measurable (section_cont false V).measurable
    (fun p => exchange p.1 V p.2)

end ChargeLimit.Push
