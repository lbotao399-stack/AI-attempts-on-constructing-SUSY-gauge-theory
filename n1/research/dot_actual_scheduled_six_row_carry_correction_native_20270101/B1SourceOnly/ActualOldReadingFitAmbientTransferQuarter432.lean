import ReadingFit.Short
import ActualOldRawPolynomialAssignedCharge432
import ActualOldFullLinearChronologicalCharge432
import ActualOldCompleteOneLabelArrayQuarter432

/-! The actual interacting response F needed in collaborator
ReadingFit.Tests.eight. Its equality follows on the literal
raw monomial basis from the complete actual output coefficient
bank; the row charge is read BEFORE any projected tests.
No use of a later character/gap assertion. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeCharacter OrderedIndex
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked
open XuGap.ActualExteriorCoefficientRead851
namespace WeightTurn

def actualOldAmbientRawFactorCharge432(p:Factor):ZMod 4:=
  match p.1 with
  | .curv _ _ _=>0
  | .gluino _ a=>if a.val<2 then 1 else -1

theorem actualOldAmbientRawFactorPhaseCharge432(p:Factor):
    factorPhase p=actualOldQuarterCharacter432 (actualOldAmbientRawFactorCharge432 p):=by
  obtain ⟨⟨ds,ρ,σ⟩|⟨ds,a⟩,c⟩:=p
  · simp [factorPhase,letterPhase,actualOldAmbientRawFactorCharge432,actualOldQuarterCharacter432]
  · by_cases h:a.val<2 <;>
      simp [factorPhase,letterPhase,spinPhase,actualOldAmbientRawFactorCharge432,
        actualOldQuarterCharacter432,h,Complex.I_sq,pow_succ]

theorem actualOldAmbientRawMonomialPhaseCharge432(l:List Factor):
    OrderedIndex.weight l=
      actualOldQuarterCharacter432 ((l.map actualOldAmbientRawFactorCharge432).sum):=by
  induction l with
  | nil=>simp [OrderedIndex.weight,actualOldQuarterCharacter432]
  | cons p ps ih=>
    simp [OrderedIndex.weight,actualOldAmbientRawFactorPhaseCharge432,actualOldQuarterCharacterAdd432] at ih ⊢
    rw [ih]

variable {X:Type}[AddCommGroup X][Module ℂ X]
variable (T:Module.End ℂ X)
variable {O:Type*}[Fintype O][LinearOrder O]
variable {E:List Factor→Type*}[∀l,Fintype (E l)][∀l,LinearOrder (E l)]
variable {I:Type*}(read:X→ₗ[ℂ](I→ℂ))(o:I→Finset O)
variable (ch:O→ZMod 4)(q:∀l,E l→ZMod 4)

/-- Actual complete physical output coefficient bank, with
same actual full chronological return per raw monomial and
profile and complete physical row. The row index retains chart/site/
observer labels even when several rows read the same exterior basis.
Each original word has its actual own finite marked roster;
no distinct source labels are identified across different inputs.
A singleton label is used as an index; its charge
is the original signed charge of that actual input word. -/
theorem actualOldAmbientTransferWordQuarter432
    (F:Raw→ₗ[ℂ]ReadingFit.Responses X)
    (readInj:Function.Injective read)
    (hTurn:∀x j,read (T x) j=
      actualOldQuarterCharacter432 (∑i∈o j,ch i)*read x j)
    (B:∀l:List Factor,ReadingFit.Multi→I→Finset (E l)→CoeffExt (Out:=O))
    (e:∀l:List Factor,E l)
    (hE:∀l,q l (e l)=(l.map actualOldAmbientRawFactorCharge432).sum)
    (hGrade:∀l α j,actualOldMarkedBankGrade432 (q l) ch (B l α j))
    (hRead:∀l α j,read (F (word l) α) j=
      actualOldMarkedOneLabelArray432 (B l α j) (e l) (o j))
    (l:List Factor)(α:ReadingFit.Multi):
    F (rawQuarter (word l)) α=T (F (word l) α):=by
  rw [rawQuarter_word,map_smul]
  apply readInj
  funext j
  change read (OrderedIndex.weight l • F (word l) α) j=
    read (T (F (word l) α)) j
  rw [map_smul,Pi.smul_apply,smul_eq_mul,hTurn,hRead]
  by_cases hz:actualOldMarkedOneLabelArray432 (B l α j) (e l) (o j)=0
  · simp [hz]
  · have he:=actualOldMarkedOneLabelArrayCharge432 (q l) ch (B l α j) (hGrade l α j) (e l) (o j) hz
    rw [hE] at he
    rw [he,←actualOldAmbientRawMonomialPhaseCharge432]

theorem actualOldAmbientTransferQuarter432
    (F:Raw→ₗ[ℂ]ReadingFit.Responses X)
    (hWord:∀l:List Factor,∀α:ReadingFit.Multi,
      F (rawQuarter (word l)) α=T (F (word l) α))
    (P:Raw)(α:ReadingFit.Multi):
    F (rawQuarter P) α=T (F P α):=by
  rw [actualOldRawActualMonomialExpansion432 P]
  -- Expand the identical original finite Raw monomial support on both sides.
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,hWord]

end WeightTurn
