import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! Exact finite product Lebesgue identification, separating physical
link and its three scalar color slots with no Jacobian factor. -/
namespace Step17Source.Occupied.Marked
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
variable {I J:Type}[Fintype I][Fintype J]
theorem actualOldNativeFiniteColorVolumeCurry432:
    MeasurePreserving (MeasurableEquiv.curry I J ℝ) volume volume:=by
  classical
  have h:MeasurePreserving (MeasurableEquiv.curry I J ℝ).symm volume volume:=by
    refine ⟨(MeasurableEquiv.curry I J ℝ).symm.measurable,?_⟩
    change Measure.map (MeasurableEquiv.curry I J ℝ).symm
      (Measure.pi fun _:I=>Measure.pi fun _:J=>(volume:Measure ℝ))=
      Measure.pi (fun _:I×J=>(volume:Measure ℝ))
    symm
    apply Measure.pi_eq
    intro s hs
    rw [MeasurableEquiv.map_apply]
    have he:(MeasurableEquiv.curry I J ℝ).symm ⁻¹' Set.univ.pi s=
        Set.univ.pi (fun i:I=>Set.univ.pi (fun j:J=>s (i,j))):=by
      ext z
      simp only [mem_preimage,mem_pi,mem_univ,true_implies]
      constructor
      · intro hz i j;exact hz (i,j)
      · intro hz p;exact hz p.1 p.2
    rw [he,Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [←Finset.prod_product',Finset.univ_product_univ]
  exact h.symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFiniteColorVolumeCurry432
