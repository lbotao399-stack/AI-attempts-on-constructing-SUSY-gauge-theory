import ActualOldPhysicalExteriorEmptyCoefficientMove432
import ActualChronologicalConnectedFullBank432
import ActualChronologicalScalarExtraction432

/-! Covariance of the literal original outer-COMPLETED connected
bank, once every actual full integrated Gamma has the physical
semilinear read. This source uses the actual ordered product
and actual external signs. Do not compare an inner conditional
coefficient or reorder independently enumerated flagged factors.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {M:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Ext"=>ExteriorAlgebra ℂ (SignedSlot (Slot M.val)→₀ℂ)
local notation "Bank"=>ExternalBank (ExtLabel:=Mark)(Out:=SignedSlot (Slot M.val))
variable (σ:ℂ→+*ℂ)(Φ:Ext→+*Ext)
variable (hc:∀c:ℂ,∀F:Ext,Φ(c•F)=σ c•Φ F)
variable (odd:Mark→Bool)
variable (hSign:∀I J:Finset Mark,σ(actualExternalProductSign odd I J)=actualExternalProductSign odd I J)

def actualOldOuterCompletedBankMove432(F:Bank):Bank:=fun I=>Φ(F I)

/-- Actual selected external-split product uses only the
true real fermionic sign, same external mark order.
No sign from an independent spin-coordinate permutation. -/
theorem actualOldOuterCompletedExternalProductMove432(A B:Bank):
    actualOldOuterCompletedBankMove432 Φ (actualEvaluatedExternalProduct odd A B)=
      actualEvaluatedExternalProduct odd (actualOldOuterCompletedBankMove432 Φ A)
        (actualOldOuterCompletedBankMove432 Φ B):=by
  classical
  funext I
  unfold actualOldOuterCompletedBankMove432 actualEvaluatedExternalProduct
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro I₁ _
  apply Finset.sum_congr rfl
  intro J _
  by_cases h:Disjoint I₁ J∧I₁∪J=I
  · simp [h,hc,hSign,map_mul]
  · simp [h]

theorem actualOldOuterCompletedOrderedBankMove432(L:List Bank):
    actualOldOuterCompletedBankMove432 Φ (actualFullBankOrderedProd odd L)=
      actualFullBankOrderedProd odd (L.map (actualOldOuterCompletedBankMove432 Φ)):=by
  induction L with
  | nil=>
    funext I
    by_cases h:I=∅ <;> simp [actualFullBankOrderedProd,actualFullBankUnit,
      actualOldOuterCompletedBankMove432,h]
  | cons A rest ih=>
    simp only [actualFullBankOrderedProd,List.map_cons]
    rw [actualOldOuterCompletedExternalProductMove432 σ Φ hc odd hSign,ih]

/-- True scalar prefactor of the same ordered log/restore
tuple: original Ursell and factorials are fixed real.
The actual list relation must preserve numbered occurrences
and the fermion signs (or be proved via actual graded bank
product invariance). No arbitrary Finset.toList reordering. -/
theorem actualOldOuterCompletedPrefactorMove432(c c':ℂ)
    (L L':List Bank)(hL:L'=L.map (actualOldOuterCompletedBankMove432 Φ))
    (hcc:σ c=c')(I:Finset Mark):
    Φ(c•actualFullBankOrderedProd odd L I)=
      c'•actualFullBankOrderedProd odd L' I:=by
  rw [hc,hcc,hL]
  congr 1
  exact congrFun (actualOldOuterCompletedOrderedBankMove432 σ Φ hc odd hSign L) I

variable {Site Label:Type}[DecidableEq Site][Fintype Label][DecidableEq Label]
variable (Γ Γ':Label→ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=Mark)(Out:=SignedSlot (Slot M.val)))
variable (hLabel:∀l,(Γ' l).markedInput=(Γ l).markedInput)
variable (hRead:∀l,(Γ' l).value=Φ((Γ l).value))

theorem actualOldOuterCompletedActivityBankMove432(l:Label):
    (Γ' l).bank=actualOldOuterCompletedBankMove432 Φ (Γ l).bank:=by
  funext I
  unfold ActualIntegratedFullActivity.bank ActualIntegratedFullActivity.labels
  rw [hLabel,hRead]
  by_cases h:I=(Γ l).markedInput.foldr (·∪·) ∅ <;>
    simp [actualOldOuterCompletedBankMove432,h]

/-- The original selected connected tuple has the same true
numbered labels and actual Ursell/divisor under the physical
support reindex. This lemma applies the map after the true
outer integration, not before the second log. -/
theorem actualOldOuterCompletedRegularTupleMove432{H:ℕ}
    (a:ActualFullRegularTuple Γ H)(a':ActualFullRegularTuple Γ' H)
    (hn:a'.1.val=a.1.val)
    (hL:(List.ofFn fun i:Fin a'.1.val=>(Γ' (a'.2 i).1).bank)=
      (List.ofFn fun i:Fin a.1.val=>(Γ (a.2 i).1).bank).map
        (actualOldOuterCompletedBankMove432 Φ))
    (hU:σ ((actualRegularTupleUrsell (actualFullActivityShape Γ) a:ℂ)/
      (a.1.val.factorial:ℂ))=
      (actualRegularTupleUrsell (actualFullActivityShape Γ') a':ℂ)/(a'.1.val.factorial:ℂ)):
    actualFullRegularTupleBank Γ' odd a'=
      actualOldOuterCompletedBankMove432 Φ (actualFullRegularTupleBank Γ odd a):=by
  funext I
  unfold actualFullRegularTupleBank actualOldOuterCompletedBankMove432
  by_cases h:a.1.val=0
  · simp [h,hn]
  · simp only [h,hn,if_false]
    exact (actualOldOuterCompletedPrefactorMove432 σ Φ hc odd hSign _ _ _ _ hL hU I).symm

end
end Step17Source.Occupied.Marked
