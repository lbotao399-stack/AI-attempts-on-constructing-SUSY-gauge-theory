import YM.RG.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! Finite-dimensional measurable bounded envelope closed under
continuous maps and finite products/sums. Used only at one fixed
original geometry; no uniform period estimate. -/
namespace Paper
open YM MeasureTheory Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 700000
variable {ι X Y:Type*}[MeasurableSpace ι]
variable [NormedAddCommGroup X][ProperSpace X][MeasurableSpace X][BorelSpace X]
variable [NormedAddCommGroup Y][MeasurableSpace Y][BorelSpace Y][SecondCountableTopology Y]

theorem actualPaperNativeEnvelopeComp432(F:ι→X)(h:RG.Envelope F)(g:X→Y)(hg:Continuous g):
    RG.Envelope (fun i=>g (F i)):=by
  obtain ⟨C,hC⟩:=h.cost
  obtain ⟨D,hD⟩:=(isCompact_closedBall (0:X) C).bddAbove_image hg.norm.continuousOn
  exact ⟨hg.measurable.comp h.meas,D,fun i=>hD ⟨F i,mem_closedBall_zero_iff.mpr (hC i),rfl⟩⟩

theorem actualPaperNativeEnvelopeProd432(F:ι→X)(G:ι→Y)(hF:RG.Envelope F)(hG:RG.Envelope G):
    RG.Envelope (fun i=>(F i,G i)):=by
  obtain ⟨C,hC⟩:=hF.cost
  obtain ⟨D,hD⟩:=hG.cost
  exact ⟨hF.meas.prodMk hG.meas,max C D,fun i=>(le_of_eq (Prod.norm_def _)).trans (max_le_max (hC i) (hD i))⟩

theorem actualPaperNativeEnvelopeSum432{κ:Type*}(F:κ→ι→Y)(s:Finset κ)
    (h:∀i∈s,RG.Envelope (F i)):
    RG.Envelope (fun x=>∑i∈s,F i x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>exact ⟨by simp,0,by simp⟩
  | @insert a s ha ih=>
    obtain ⟨C,hC⟩:=(h a (by simp)).cost
    obtain hS:=ih (fun i hi=>h i (by simp [hi]))
    obtain ⟨D,hD⟩:=hS.cost
    refine ⟨?_,C+D,?_⟩
    · simp only [Finset.sum_insert ha]
      exact (h a (by simp)).meas.add hS.meas
    · intro x
      rw [Finset.sum_insert ha]
      exact (norm_add_le ..).trans (add_le_add (hC x) (hD x))
end
end Paper
#print axioms Paper.actualPaperNativeEnvelopeComp432
#print axioms Paper.actualPaperNativeEnvelopeProd432
#print axioms Paper.actualPaperNativeEnvelopeSum432
