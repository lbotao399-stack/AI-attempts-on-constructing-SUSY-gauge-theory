import ChargeLimit.HaarInsert

/-! Independent Haar multipliers in arbitrary selected coordinates.
The change of variables uses both left and right invariance. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

abbrev law (E : Type) [Fintype E] : Measure (Links E) := Measure.pi fun _ => haar

lemma descent {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {τ : Measure Z} {f : X → Y} {g : Y → Z}
    (hf : MeasurePreserving f μ ν) (hg : Measurable g) (hc : MeasurePreserving (g ∘ f) μ τ) :
    MeasurePreserving g ν τ := by
  refine ⟨hg,?_⟩
  rw [← hf.map_eq,Measure.map_map hg hf.measurable,hc.map_eq]

variable [Fintype D] [Fintype E]

lemma left (g : Links E) : MeasurePreserving (fun U => g * U) (law E) (law E) :=
  measurePreserving_pi (fun _ : E => haar) (fun _ => haar)
    (f:=fun e x => g e * x) fun _ => measurePreserving_mul_left haar _

lemma right_one (g : SU2) : MeasurePreserving (fun U => U * g) haar haar := by
  have hm : Measurable fun U : SU2 => U * g := measurable_id.mul_const _
  letI : IsProbabilityMeasure (haar.map (· * g)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  exact ⟨hm,Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

lemma right (g : Links E) : MeasurePreserving (fun U => U * g) (law E) (law E) :=
  measurePreserving_pi (fun _ : E => haar) (fun _ => haar)
    (f:=fun e x => x * g e) fun _ => right_one _

theorem shear (L R : Links E → Links D) (hL : Continuous L) (hR : Continuous R) :
    MeasurePreserving (fun z : Links E × Links D => (z.1,L z.1 * z.2 * R z.1))
      ((law E).prod (law D)) ((law E).prod (law D)) := by
  apply (MeasurePreserving.id (law E)).skew_product (g:=fun U V => L U * V * R U)
  · exact (((hL.comp continuous_fst).mul continuous_snd).mul
      (hR.comp continuous_fst)).measurable
  exact Eventually.of_forall fun U => ((right (R U)).comp (left (L U))).map_eq

end ChargeLimit.Haar
