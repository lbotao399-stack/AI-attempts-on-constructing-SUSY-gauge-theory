import ActualOldReadingFitPhysicalPureRegisteredTests432
import ActualOldReadingFitRegisteredArbitraryOrderBand432
import LevelFlow.Weights

/-! Exact native LevelFlow.Field from merged #2831. The actual
finite tensor producer lands in its existing range of part,
with literal same Label; no alternative homogeneous splitting.
The actual band table uses the original measured/smooth kernel. -/
noncomputable section
open scoped BigOperators
namespace LevelFlow
open LatticeGap LatticeCharacter ReadingFit WeightTurn

theorem actualOldPureLabelSpace_eqSpace432(n:ℕ):
    actualOldPureLabelSpace432 n=Space n:=by
  ext v
  constructor
  · intro h
    exact ⟨v,(show PureWeight n v from h)⟩
  · rintro ⟨v0,hv0⟩
    change PureWeight n v
    rw [←hv0]
    exact homogeneous_part _ _

def actualOldFinitePhysicalProbeField432 {k:ℕ}
    (B:ActualOldFinitePhysicalProbeTensor432 k):Field k:=
  send k B.label

theorem actualOldFinitePhysicalProbeField_label432 {k:ℕ}
    (B:ActualOldFinitePhysicalProbeTensor432 k):
    takeLabel k (actualOldFinitePhysicalProbeField432 B)=B.label:=by
  rw [actualOldFinitePhysicalProbeField432,part_at]
  exact B.label.property

variable {X Probe:Type}[AddCommGroup X][Module ℂ X]
variable (orders:Probe→List ℕ)
variable (component:∀n,∀a l,curvature (orders a)+weight l=n→Field n→ₗ[ℂ]ℂ)
variable (sample:Probe→X→ₗ[ℂ]ArrayRow)
variable (K:ActualOldRegisteredKernel432)(M:ℕ)[NeZero M]
local notation "P" => actualOldRegisteredPhysicalTable432 K M

theorem actualOldLevelFlowProbeSeparation432
    (hEval:∀n,0<n→∀v:Field n,
      (∀a l e,component n a l e v=0)→∀Φ:Smooth,Φ.eval (takeLabel n v).val=0):
    ∀n,0<n→Function.Injective (actualOldProbeComponentMap432 orders component n):=by
  intro n hn v w heq
  apply sub_eq_zero.mp
  apply (Space n).subtype_injective
  have hz:∀a l e,component n a l e (v-w)=0:=by
    intro a l e
    rw [map_sub,sub_eq_zero]
    exact congrFun (congrFun (congrFun heq a) l) e
  exact actualOldLabelAllSmoothZero432 (takeLabel n (v-w)) (hEval n hn _ hz)

theorem actualOldLevelFlowProbeImage432
    (B:∀n,X→ActualOldFinitePhysicalProbeTensor432 n)
    (hRead:∀n,0<n→∀x a l e,
      component n a l e (actualOldFinitePhysicalProbeField432 (B n x))=tensor P (sample a x) l):
    ∀n,0<n→∀x,actualOldProbeTensorMap432 orders P sample n x∈
      LinearMap.range (actualOldProbeComponentMap432 orders component n):=by
  intro n hn x
  refine ⟨actualOldFinitePhysicalProbeField432 (B n x),?_⟩
  funext a l e
  exact hRead n hn x a l e

def actualOldPhysicalLevelFlowTests432
    (B:∀n,X→ActualOldFinitePhysicalProbeTensor432 n)
    (hRead:∀n,0<n→∀x a l e,
      component n a l e (actualOldFinitePhysicalProbeField432 (B n x))=tensor P (sample a x) l)
    (hEval:∀n,0<n→∀v:Field n,
      (∀a l e,component n a l e v=0)→∀Φ:Smooth,Φ.eval (takeLabel n v).val=0)
    (turn:Module.End ℂ X)
    (before:∀a x,sample a (turn x)=rho (sample a x))
    (after:∀n,0<n→∀a l e v,component n a l e (quarter n v)=phase l*component n a l e v):
    Tests X Field:=
  actualOldRegisteredTests432 orders component P sample
    (actualOldLevelFlowProbeSeparation432 orders component hEval)
    (actualOldLevelFlowProbeImage432 orders component sample K M B hRead)
    (actualOldRegisteredPhysicalTable_origin432 K M) turn quarter before after

end LevelFlow
