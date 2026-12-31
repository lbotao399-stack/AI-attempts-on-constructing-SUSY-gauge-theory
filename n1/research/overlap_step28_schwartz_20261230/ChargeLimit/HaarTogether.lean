import ChargeLimit.HaarFactor

/-! Two rounds of independent resampling. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

lemma staged_cont {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X × Y → X} {g : X × Z → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z : X × Y × Z => g (f (z.1,z.2.1),z.2.2)) := by
  have hh : Continuous (fun z : X × Y × Z => (z.1,z.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  exact hg.comp ((hf.comp hh).prodMk (continuous_snd.comp continuous_snd))

lemma staged_law {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {τ : Measure Z} [SFinite μ] [SFinite ν] [SFinite τ]
    {f : X × Y → X} {g : X × Z → X} (hf : MeasurePreserving f (μ.prod ν) μ)
    (hg : MeasurePreserving g (μ.prod τ) μ) :
    MeasurePreserving (fun z : X × Y × Z => g (f (z.1,z.2.1),z.2.2)) (μ.prod (ν.prod τ)) μ := by
  have ht := (measurePreserving_prodAssoc μ ν τ).symm
  have hc := hf.prod (MeasurePreserving.id τ)
  exact hg.comp (hc.comp ht)

namespace Chart
variable {F : Type} (C : Chart D E) (A : Chart F E)

def together (z : Links E × Links D × Links F) : Links E :=
  A.fill (C.fill z.1 z.2.1) z.2.2

lemma together_cont : Continuous (C.together A) :=
  staged_cont C.fill_cont A.fill_cont

theorem together_law [Fintype D] [Fintype E] [Fintype F] :
    MeasurePreserving (C.together A)
      ((law E).prod ((law D).prod (law F))) (law E) :=
  staged_law C.fill_law A.fill_law

end Chart
end ChargeLimit.Haar
