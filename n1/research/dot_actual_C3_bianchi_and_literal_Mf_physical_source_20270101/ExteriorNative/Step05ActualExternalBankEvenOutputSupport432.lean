import Step05ActualEvenExternalBankProductClosure432
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Data.Finset.Sort

/-! Literal original actual exterior output basis and coefficient
from OriginalActualExteriorCoefficientRead851, extracted unchanged.
Its sorted-word expansion proves even-bank witness from actual
nonzero coordinate support, so scalar integration preserves parity. -/
noncomputable section
namespace XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
variable {O:Type}[LinearOrder O]
local notation "V" => (O→₀ℂ)
local notation "Ext" => ExteriorAlgebra ℂ V

def actualOutputBasis : Module.Basis (Finset O) ℂ Ext :=
  (Finsupp.basisSingleOne (R:=ℂ) (ι:=O)).ExteriorAlgebra

def actualOutputCoefficient (target:Finset O):Ext→ₗ[ℂ] ℂ:=
  (actualOutputBasis (O:=O)).coord target

end XuGap.ActualExteriorCoefficientRead851

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
variable {O:Type}[LinearOrder O]
local notation "V" => (O→₀ℂ)
local notation "Ext" => ExteriorAlgebra ℂ V

theorem actualSortedOutputBasisVectorWord432 (w:List O)(hw:w.Pairwise (·<·)):
    actualOutputBasis (O:=O) w.toFinset=
      actualExteriorVectorWord432 (w.map (fun i=>(Finsupp.single i 1:V))):=by
  classical
  let f : Fin w.length ↪o O:=OrderEmbedding.ofStrictMono w.get (fun _ _ h=>hw.rel_get_of_lt h)
  let s:=Set.powersetCard.ofFinEmbEquiv f
  have hs:s.val=w.toFinset:=by
    ext i
    change i∈s ↔ i∈w.toFinset
    rw [show s=Set.powersetCard.ofFinEmbEquiv f by rfl,
      Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,List.mem_toFinset]
    change (∃j:Fin w.length,f j=i)↔i∈w
    exact List.mem_iff_get.symm
  rw [←hs]
  unfold actualOutputBasis
  rw [ExteriorAlgebra.basis_apply_powersetCard]
  change ExteriorAlgebra.ιMulti ℂ w.length
    ((Finsupp.basisSingleOne (R:=ℂ) (ι:=O)) ∘ (Set.powersetCard.ofFinEmbEquiv.symm s))=_
  rw [show Set.powersetCard.ofFinEmbEquiv.symm s=f by exact Set.powersetCard.ofFinEmbEquiv.symm_apply_apply f]
  rw [ExteriorAlgebra.ιMulti_apply]
  unfold actualExteriorVectorWord432
  rw [List.map_map]
  have hl:List.ofFn (fun i:Fin w.length=>w.get i)=w:=List.ofFn_getElem
  have hm:List.ofFn (fun i:Fin w.length=>ExteriorAlgebra.ι ℂ (Finsupp.single (w.get i) (1:ℂ)))=
      w.map (fun i=>ExteriorAlgebra.ι ℂ (Finsupp.single i (1:ℂ))):=by
    change List.ofFn ((fun i=>ExteriorAlgebra.ι ℂ (Finsupp.single i (1:ℂ))) ∘ w.get)=_
    rw [←List.map_ofFn,hl]
  change (List.ofFn (fun i:Fin w.length=>ExteriorAlgebra.ι ℂ
    ((Finsupp.basisSingleOne (R:=ℂ) (ι:=O)) (w.get i)))).prod=_
  simpa only [Finsupp.coe_basisSingleOne,Function.comp_def] using congrArg List.prod hm

theorem actualOutputBasisSortedWord432 (I:Finset O):
    actualOutputBasis (O:=O) I=
      actualExteriorVectorWord432 (I.sort.map (fun i=>(Finsupp.single i 1:V))):=by
  classical
  have h:=actualSortedOutputBasisVectorWord432 I.sort (Finset.sortedLT_sort I).pairwise
  simpa using h

variable {E:Type}[LinearOrder E][Fintype E][Fintype O]
theorem actualEvenExternalBankOfOutputSupport432 (odd:E→Bool)(F:Finset E→Ext)
    (h:∀I o,actualOutputCoefficient o (F I)≠0→
      o.card%2=actualExternalOddCount432 odd I%2):
    actualEvenExternalBank432 odd F:=by
  classical
  intro I
  rw [←(actualOutputBasis (O:=O)).sum_repr (F I)]
  apply actualWordParityFiniteSum432 Finset.univ
  intro o _
  by_cases hzero:actualOutputCoefficient o (F I)=0
  · refine ⟨[],?_,by simp⟩
    change actualOutputCoefficient o (F I) • actualOutputBasis o = _
    simp [hzero,actualExteriorWordTermSum432]
  · refine ⟨[(actualOutputCoefficient o (F I),o.sort.map (fun i=>(Finsupp.single i 1:V)))],?_,?_⟩
    · change actualOutputCoefficient o (F I) • actualOutputBasis o = _
      simp [actualExteriorWordTermSum432,actualExteriorWordTermValue432,
        actualOutputBasisSortedWord432]
    · intro a ha
      have ha':a=(actualOutputCoefficient o (F I),o.sort.map (fun i=>(Finsupp.single i 1:V))):=
        List.mem_singleton.mp ha
      subst a
      simpa using h I o hzero

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEvenExternalBankOfOutputSupport432

