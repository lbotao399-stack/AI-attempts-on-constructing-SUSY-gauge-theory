import ActualOldOuterCompletedPhysicalGraphRelabel432

/-! Direct actual completed regular tuple, transported on the
same original numbered positions by true physical X,D map.
Ursell and divisor now derived, no free prefactor equality.
Full Gamma numerical semilinear covariance still required.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {M:ℕ+}{Mark Site Label:Type}
  [Fintype Mark][LinearOrder Mark][DecidableEq Site][Fintype Label][DecidableEq Label]
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Out"=>SignedSlot (Slot M.val)
local notation "Ext"=>ExteriorAlgebra ℂ (Out→₀ℂ)
variable (σ:ℂ→+*ℂ)(Φ:Ext→+*Ext)
variable (hc:∀c:ℂ,∀F:Ext,Φ(c•F)=σ c•Φ F)
variable (odd:Mark→Bool)
variable (Γ Γ':Label→ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=Mark)(Out:=Out))
variable (s:Site≃Site)(e:Label≃Label)
variable (hX:∀l,(Γ' (e l)).X=(Γ l).X.map s.toEmbedding)
variable (hD:∀l,(Γ' (e l)).D=(Γ l).D.map s.toEmbedding)
variable (hMarked:∀l,(Γ' (e l)).markedInput=(Γ l).markedInput)
variable (hRead:∀l,(Γ' (e l)).value=Φ((Γ l).value))

theorem actualOldPhysicalRelabelledActivityBank432(l:Label):
    (Γ' (e l)).bank=actualOldOuterCompletedBankMove432 Φ (Γ l).bank:=by
  funext I
  unfold ActualIntegratedFullActivity.bank ActualIntegratedFullActivity.labels
  rw [hMarked,hRead]
  by_cases h:I=(Γ l).markedInput.foldr (·∪·) ∅ <;>
    simp [actualOldOuterCompletedBankMove432,h]

def actualOldFullPhysicalTupleRelabel432(H:ℕ):
    ActualFullRegularTuple Γ H≃ActualFullRegularTuple Γ' H:=
  actualOldRegularTupleRelabel432 (actualFullActivityShape Γ) (actualFullActivityShape Γ') s e hD H

theorem actualOldPhysicalRegularTupleMove432{H:ℕ}(a:ActualFullRegularTuple Γ H):
    actualFullRegularTupleBank Γ' odd (actualOldFullPhysicalTupleRelabel432 Γ Γ' s e hD H a)=
      actualOldOuterCompletedBankMove432 Φ (actualFullRegularTupleBank Γ odd a):=by
  have hSign:∀I J:Finset Mark,σ(actualExternalProductSign odd I J)=actualExternalProductSign odd I J:=by
    intro I J; simp [actualExternalProductSign]
  let a':=actualOldFullPhysicalTupleRelabel432 Γ Γ' s e hD H a
  apply actualOldOuterCompletedRegularTupleMove432 σ Φ hc odd hSign Γ Γ' a a'
  · rfl
  · rw [List.map_ofFn]
    congr 1
    funext i
    exact actualOldPhysicalRelabelledActivityBank432 Φ Γ Γ' e hMarked hRead (a.2 i).1
  · have hu:=actualOldRegularTupleUrsellRelabel432
      (actualFullActivityShape Γ) (actualFullActivityShape Γ') s e hX hD a
    change _= (actualRegularTupleUrsell (actualFullActivityShape Γ') a':ℂ)/(a'.1.val.factorial:ℂ)
    rw [hu]
    simp [a']

/-- Exact physical omission support relation supplies a
bijection of the actual omitted regular connected tuple
labels. Original multiplicity must be transported with this
bijection, never inferred from intersection cardinal. -/
def actualOldFullOmittedPhysicalRelabel432(H:ℕ)(F:Finset Label):
    actualFullOmittedRegular Γ F (H:=H)≃
      actualFullOmittedRegular Γ' (F.map e.toEmbedding) (H:=H):=
  Equiv.subtypeEquiv (actualOldFullPhysicalTupleRelabel432 Γ Γ' s e hD H)
    (fun a=> (actualOldOmittedRegularRelabel432 (actualFullActivityShape Γ)
      (actualFullActivityShape Γ') s e hX hD F a).symm)

end
end Step17Source.Occupied.Marked
