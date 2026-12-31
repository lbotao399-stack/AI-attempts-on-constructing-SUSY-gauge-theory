import ChargeLimit.HaarChart
import ChargeLimit.HaarResample

/-! A product formula for the full law, hence also for observables
depending on the unused coordinates. The probability measure here
is the original product Haar before inserting the Wilson weight. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

namespace Chart
variable [Fintype D] [Fintype E] (C : Chart D E)

theorem fill_law :
    MeasurePreserving (fun z : Links E × Links D => C.fill z.1 z.2)
      ((law E).prod (law D)) (law E) :=
  (put_law C.slot).comp (shear _ _ C.left_cont.inv C.right_cont.inv)

theorem read_law : MeasurePreserving C.read (law E) (law D) := by
  refine descent C.fill_law C.read_cont.measurable ?_
  have he : (C.read ∘ fun z : Links E × Links D => C.fill z.1 z.2) = Prod.snd :=
    funext fun _ => C.read_fill _ _
  rw [he]
  exact measurePreserving_snd

theorem joint {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f : Links E → Y}
    (hf : MeasurePreserving f (law E) μ)
    (he : ∀ U W, f (C.fill U W) = f U) :
    MeasurePreserving (fun U => (f U,C.read U)) (law E) (μ.prod (law D)) := by
  refine descent C.fill_law (hf.measurable.prodMk C.read_cont.measurable) ?_
  have hh : ((fun U => (f U,C.read U)) ∘ fun z : Links E × Links D => C.fill z.1 z.2) =
      Prod.map f id := funext fun z => Prod.ext (he _ _) (C.read_fill _ _)
  rw [hh]
  exact hf.prod (MeasurePreserving.id _)

end Chart
end ChargeLimit.Haar
