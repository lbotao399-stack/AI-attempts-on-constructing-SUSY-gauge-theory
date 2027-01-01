import ActualOldCurrentOptionalUnitPrior432
import ActualOldInheritedChosenBasisProvenance432

/-! Current scalar ratio tickets are literal inherited
optional UNIT roles after their numerical Mayer values
are placed exactly once in Weight. Inserting any genuine
such unit key creates exactly one nonzero external/basis
split: both chosen first subsets are empty and the
remaining subsets unchanged. No new occupied legs, no
new source mark, no extra factorial. Graph/read changes
are NOT inferred from this algebra; they need the exact
actual support quotient. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickOrderedRecords851
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Ext"=>OldInheritedExt432 N.val
local notation "Bank"=>Finset Mark→Ext

def actualOldRatioOptionalUnitBank432:Bank:=fun J=>if J=∅ then 1 else 0

theorem actualOldRatioOptionalUnitCoefficient432(J:Finset Mark)(B:Basis):
    actualOutputCoefficient B (actualOldRatioOptionalUnitBank432 J)=
      if J=∅∧B=∅ then 1 else 0:=by
  classical
  have he:actualOutputBasis (O:=SignedSlot (Slot N.val)) ∅=(1:Ext):=by
    simpa [openProduct] using actualSortedOpenBasis (O:=SignedSlot (Slot N.val)) [] (by simp)
  by_cases h:J=∅
  · simp [actualOldRatioOptionalUnitBank432,h,←he,actualOutputCoefficient]
  · simp [actualOldRatioOptionalUnitBank432,h]

/-- Exact local nonzero unit branch. If the first external
or basis subset is nonempty, or remaining subsets are not
the input subsets, its original chosen coefficient is zero. -/
theorem actualOldRatioOptionalUnitConsProvenance432(odd:Mark→Bool)
    (w:List Bank)(S I J:Finset Mark)(cs:List(Finset Mark×Finset Mark))
    (A B C:Basis)(bs:List(Basis×Basis)):
    actualOldInheritedChosenProvenance432 odd
      (actualOldRatioOptionalUnitBank432::w) S ((I,J)::cs) A ((B,C)::bs)=
      if I=∅∧J=S∧B=∅∧C=A then
        actualOldInheritedChosenProvenance432 odd w S cs A bs else 0:=by
  classical
  have he:actualOutputBasis (O:=SignedSlot (Slot N.val)) ∅=(1:Ext):=by
    simpa [openProduct] using actualSortedOpenBasis (O:=SignedSlot (Slot N.val)) [] (by simp)
  by_cases hI:I=∅ <;> by_cases hB:B=∅
  · subst I;subst B
    by_cases hJ:J=S <;> by_cases hC:C=A <;>
      simp [actualOldInheritedChosenProvenance432,actualOldRatioOptionalUnitCoefficient432,
        actualExternalProductSign,hJ,hC,he,actualOutputCoefficient]
  · simp [actualOldInheritedChosenProvenance432,actualOldRatioOptionalUnitCoefficient432,hI,hB]
  · simp [actualOldInheritedChosenProvenance432,actualOldRatioOptionalUnitCoefficient432,hI,hB]
  · simp [actualOldInheritedChosenProvenance432,actualOldRatioOptionalUnitCoefficient432,hI,hB]

/-- Insert a unit position into the actual chosen split
at the current recursive position, with cumulative
remaining external subset and original selected basis. -/
def actualOldRatioInsertUnitExternal432:
    ℕ→Finset Mark→List(Finset Mark×Finset Mark)→List(Finset Mark×Finset Mark)
  | 0,S,cs=>(∅,S)::cs
  | _+1,S,[]=>(∅,S)::[]
  | k+1,S,(I,J)::cs=>(I,J)::actualOldRatioInsertUnitExternal432 k J cs

def actualOldRatioInsertUnitBasis432:
    ℕ→Basis→List(Basis×Basis)→List(Basis×Basis)
  | 0,A,bs=>(∅,A)::bs
  | _+1,A,[]=>(∅,A)::[]
  | k+1,A,(B,C)::bs=>(B,C)::actualOldRatioInsertUnitBasis432 k C bs

def actualOldRatioInsertUnitRole432:ℕ→List Bank→List Bank
  | 0,w=>actualOldRatioOptionalUnitBank432::w
  | _+1,[]=>[actualOldRatioOptionalUnitBank432]
  | k+1,F::w=>F::actualOldRatioInsertUnitRole432 k w

theorem actualOldRatioOptionalUnitInsertProvenance432(odd:Mark→Bool)
    (w:List Bank)(k:ℕ)(hk:k≤w.length)
    (S:Finset Mark)(cs:List(Finset Mark×Finset Mark))(hcs:cs.length=w.length)
    (A:Basis)(bs:List(Basis×Basis))(hbs:bs.length=w.length):
    actualOldInheritedChosenProvenance432 odd (actualOldRatioInsertUnitRole432 k w)
      S (actualOldRatioInsertUnitExternal432 k S cs)
      A (actualOldRatioInsertUnitBasis432 k A bs)=
      actualOldInheritedChosenProvenance432 odd w S cs A bs:=by
  induction k generalizing w S cs A bs with
  | zero=>simp [actualOldRatioInsertUnitRole432,actualOldRatioInsertUnitExternal432,
      actualOldRatioInsertUnitBasis432,actualOldRatioOptionalUnitConsProvenance432]
  | succ k ih=>
    cases w with
    | nil=>simp at hk
    | cons F w=>
      cases cs with
      | nil=>simp at hcs
      | cons ij cs=>
        cases bs with
        | nil=>simp at hbs
        | cons bc bs=>
          rcases ij with ⟨I,J⟩
          rcases bc with ⟨B,C⟩
          simp only [actualOldRatioInsertUnitRole432,actualOldRatioInsertUnitExternal432,
            actualOldRatioInsertUnitBasis432,actualOldInheritedChosenProvenance432]
          by_cases h:Disjoint I J∧I∪J=S
          · simp only [h,if_true]
            rw [ih w (by simpa using hk) J cs (by simpa using hcs) C bs (by simpa using hbs)]
          · simp [h]

/-- Direct actual current Optional key's value equals the
unit role inserted above, with its original own physical
read/guard preserved separately. -/
variable {G E K Optional:Type}[Fintype G][DecidableEq G][Fintype E]
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
theorem actualOldRatioCurrentOptionalUnitBankEq432(T:Prior)(u:Optional):
    actualOldLaterPhysicalRoleEntry432 D SLog mult
      (actualOldCurrentOptionalUnitPrior432 D SLog mult T) (.inr (.inl u))=
        actualOldRatioOptionalUnitBank432:=by
  funext J
  exact actualOldCurrentOptionalUnitEntry432 D SLog mult T u J

end
end Step17Source.Occupied.Marked
