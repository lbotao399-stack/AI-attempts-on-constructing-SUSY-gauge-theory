import ActualOldOuterCompletedRegularTuplePhysicalMove432

/-! The actual finite original second-log regular tuples and
the actual omitted connected tuples, summed only AFTER every
Gamma is outer-completed. True tuple recoding gives the
literal finite sum, with original Ursell/divisor inside
each term; no multiplicity or extra factorial. Source-only. -/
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

/-- All actual numbered regular tuples at one finite
original truncation; the true real Ursell and factorial
are already paid in each tuple bank. -/
theorem actualOldPhysicalRegularTupleSumMove432(H:ℕ)(I:Finset Mark):
    (∑a:ActualFullRegularTuple Γ' H,actualFullRegularTupleBank Γ' odd a I)=
      Φ(∑a:ActualFullRegularTuple Γ H,actualFullRegularTupleBank Γ odd a I):=by
  classical
  rw [←(actualOldFullPhysicalTupleRelabel432 Γ Γ' s e hD H).sum_comp]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact congrFun (actualOldPhysicalRegularTupleMove432 σ Φ hc odd Γ Γ' s e
    hX hD hMarked hRead a) I

/-- The exact actual omitted tuple set relative to its
true selected flagged support. This is not a geometric
superset bound: the actual union-hit predicate is preserved. -/
theorem actualOldPhysicalOmittedTupleSumMove432(H:ℕ)(F:Finset Label)(I:Finset Mark):
    (∑a:actualFullOmittedRegular Γ' (F.map e.toEmbedding) (H:=H),
      actualFullRegularTupleBank Γ' odd a.val I)=
      Φ(∑a:actualFullOmittedRegular Γ F (H:=H),
        actualFullRegularTupleBank Γ odd a.val I):=by
  classical
  rw [←(actualOldFullOmittedPhysicalRelabel432 Γ Γ' s e hX hD H F).sum_comp]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact congrFun (actualOldPhysicalRegularTupleMove432 σ Φ hc odd Γ Γ' s e
    hX hD hMarked hRead a.val) I

end
end Step17Source.Occupied.Marked
