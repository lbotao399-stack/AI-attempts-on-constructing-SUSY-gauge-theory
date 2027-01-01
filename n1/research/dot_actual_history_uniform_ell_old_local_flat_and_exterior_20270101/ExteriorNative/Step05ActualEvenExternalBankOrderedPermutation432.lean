import Step05ActualExternalBankProductAssociativity432
import Mathlib.Data.List.Perm.Basic

/-! Exact original full ordered external bank product after the
isolated split; permutation invariance of genuine combined-even
activity banks, not arbitrary odd coefficient lists. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {ExtLabel Out:Type}[LinearOrder ExtLabel][Fintype ExtLabel][LinearOrder Out][Fintype Out]
abbrev CoeffExt:=ExteriorAlgebra ℂ (Out→₀ℂ)
abbrev ExternalBank:=Finset ExtLabel→CoeffExt (Out:=Out)

def actualFullBankUnit:ExternalBank (ExtLabel:=ExtLabel) (Out:=Out):=fun I=>if I=∅ then 1 else 0

def actualFullBankOrderedProd (odd:ExtLabel→Bool):
    List (ExternalBank (ExtLabel:=ExtLabel) (Out:=Out))→ExternalBank (ExtLabel:=ExtLabel) (Out:=Out)
  | []=>actualFullBankUnit
  | A::rest=>actualEvaluatedExternalProduct odd A (actualFullBankOrderedProd odd rest)

theorem actualFullBankUnitEven432 (odd:ExtLabel→Bool):
    actualEvenExternalBank432 (O:=Out) odd actualFullBankUnit:=by
  classical
  intro I
  by_cases h:I=∅
  · subst I
    refine ⟨[(1,[])],?_,?_⟩
    · simp [actualFullBankUnit,actualExteriorWordTermSum432,actualExteriorWordTermValue432,
        actualExteriorVectorWord432]
    · simp [actualExternalOddCount432]
  · exact ⟨[],by simp [actualFullBankUnit,h,actualExteriorWordTermSum432],by simp⟩

theorem actualFullBankOrderedProdEven432 (odd:ExtLabel→Bool)
    (l:List (ExternalBank (ExtLabel:=ExtLabel) (Out:=Out)))
    (hl:∀F∈l,actualEvenExternalBank432 odd F):
    actualEvenExternalBank432 odd (actualFullBankOrderedProd odd l):=by
  induction l with
  | nil=>exact actualFullBankUnitEven432 odd
  | cons F l ih=>
    exact actualEvenExternalBankProductClosed432 odd F _ (hl F (by simp))
      (ih (fun G hG=>hl G (by simp [hG])))

theorem actualFullBankOrderedProdPerm432 (odd:ExtLabel→Bool)
    (l r:List (ExternalBank (ExtLabel:=ExtLabel) (Out:=Out)))(hp:l.Perm r)
    (hl:∀F∈l,actualEvenExternalBank432 odd F):
    actualFullBankOrderedProd odd l=actualFullBankOrderedProd odd r:=by
  induction hp with
  | nil=>rfl
  | cons a hp ih=>
    simp only [actualFullBankOrderedProd]
    rw [ih (fun F hF=>hl F (by simp [hF]))]
  | swap a b l=>
    funext S
    simp only [actualFullBankOrderedProd]
    have ha:=hl a (by simp)
    have hb:=hl b (by simp)
    calc
      _=actualEvaluatedExternalProduct odd (actualEvaluatedExternalProduct odd b a)
        (actualFullBankOrderedProd odd l) S:=
        (actualEvaluatedExternalProductAssoc432 odd b a _ S).symm
      _=actualEvaluatedExternalProduct odd (actualEvaluatedExternalProduct odd a b)
        (actualFullBankOrderedProd odd l) S:=by
          have hc:actualEvaluatedExternalProduct odd b a=actualEvaluatedExternalProduct odd a b:=
            funext (actualEvenExternalBankProductComm432 odd b a hb ha)
          rw [hc]
      _=_:=actualEvaluatedExternalProductAssoc432 odd a b _ S
  | trans h₁ h₂ ih₁ ih₂=>
    exact (ih₁ hl).trans (ih₂ (fun F hF=>hl F (h₁.mem_iff.mpr hF)))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFullBankOrderedProdEven432
#print axioms Step17Source.Occupied.Marked.actualFullBankOrderedProdPerm432

