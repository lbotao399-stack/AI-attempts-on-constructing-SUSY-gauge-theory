import ActualOldReadingFitPureLabelMenu432
import ActualOldReadingFitRegisteredProbeTests432

/-! The actual Read image receipt is supplied by a finite
literal Raw representative of the complete physical polarized
tensor, with genuine coefficient readback. Not an arbitrary
surjectivity hypothesis on a chosen field space. -/
noncomputable section
open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
namespace ReadingFit
open WeightTurn

structure ActualOldFinitePhysicalProbeTensor432(k:ℕ) where
  Index:Type
  finite:Fintype Index
  count:Index→ℕ
  letters:∀i,Fin (count i)→Letter
  coeff:∀i,(Fin (count i)→Fin 3)→ℂ
  nonempty:∀i,0<count i
  weight:∀i,∀c:Fin (count i)→Fin 3,wordWeight (List.ofFn fun j=>(letters i j,c j))=k
  invariant:∀i,∀u:SU2,∀d:Fin (count i)→Fin 3,
      (∑c,coeff i c*(∏j,(adjColor u (c j) (d j):ℂ)))=coeff i d

def ActualOldFinitePhysicalProbeTensor432.label {k:ℕ}
    (B:ActualOldFinitePhysicalProbeTensor432 k):actualOldPureLabelSpace432 k:=by
  letI:=B.finite
  exact actualOldRawFiniteColorTensorMenu432 B.count B.letters B.coeff k
    B.nonempty B.weight B.invariant

variable {X Probe:Type}[AddCommGroup X][Module ℂ X]
variable (orders:Probe→List ℕ)
variable (component:∀n,∀a l,curvature (orders a)+weight l=n→
  actualOldPureLabelSpace432 n→ₗ[ℂ]ℂ)
variable (P:Symbol)(sample:Probe→X→ₗ[ℂ]ArrayRow)

/-- B must be produced by the actual original polarized Fields(3)
finite shape coefficient extraction on the complete registered
array, not chosen to solve a system. The readback is the
finite tensor polarization identity on each real physical test. -/
theorem actualOldRegisteredProbeTensorImage432
    (B:∀n,X→ActualOldFinitePhysicalProbeTensor432 n)
    (hRead:∀n,0<n→∀x a l e,
      component n a l e (B n x).label=tensor P (sample a x) l):
    ∀n,0<n→∀x,actualOldProbeTensorMap432 orders P sample n x∈
      LinearMap.range (actualOldProbeComponentMap432 orders component n):=by
  intro n hn x
  refine ⟨(B n x).label,?_⟩
  funext a l e
  exact hRead n hn x a l e

/-- Same actual pure Label, complete invariant physical tensor
producer and registered coordinate separation. This invokes
existing actual probe map, not an independently chosen projection. -/
def actualOldPureRegisteredTests432
    (B:∀n,X→ActualOldFinitePhysicalProbeTensor432 n)
    (hRead:∀n,0<n→∀x a l e,
      component n a l e (B n x).label=tensor P (sample a x) l)
    (hInject:∀n,0<n→Function.Injective (actualOldProbeComponentMap432 orders component n))
    (origin:AtOrigin P)(turn:Module.End ℂ X)
    (before:∀a x,sample a (turn x)=rho (sample a x))
    (after:∀n,0<n→∀a l e v,
      component n a l e (actualOldPureLabelSpin432 n v)=phase l*component n a l e v):
    Tests X (fun n=>actualOldPureLabelSpace432 n):=
  actualOldRegisteredTests432 orders component P sample hInject
    (actualOldRegisteredProbeTensorImage432 orders component P sample B hRead)
    origin turn actualOldPureLabelSpin432 before after

end ReadingFit
