import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OriginalActualCommonTreeGauge851

noncomputable section
namespace XuGap.ActualCommonTreeGauge851
open ActualFiniteSU2OverlapU01
abbrev SignedSlot (F:Type*) := Sum F F
abbrev PhysicalComparisonTerm (F:Type*) := ℂ × List (SignedSlot F)
open scoped Matrix BigOperators
abbrev SiteMode := Fin 4 × Fin 3

-- Each subset has a single oriented enumeration. Use exactly same
-- order in minor and creators, so no arbitrary order lost.
def localModeEnum (A:Finset SiteMode)(i:Fin A.card):SiteMode:=
  (((Fintype.equivFin A).symm (Fin.cast (by simp) i)):SiteMode)

def localGaugeO (r:SU2):Matrix SiteMode SiteMode ℂ:=
  fun a b=>if a.1=b.1 then (adjColor r a.2 b.2:ℂ) else 0

def localGaugeMinor (r:SU2)(A B:Finset SiteMode)(h:A.card=B.card):
    Matrix (Fin A.card) (Fin A.card) ℂ:=
  fun i j=>localGaugeO r⁻¹ (localModeEnum A i) (localModeEnum B (Fin.cast h j))

variable {n:ℕ}
def localModeSlot (x:Site n)(a:SiteMode):Slot n:=(x,a.1,a.2)

def localCreators (x:Site n)(A:Finset SiteMode):List (SignedSlot (Slot n)):=
  List.ofFn fun i:Fin A.card=>Sum.inl (localModeSlot x (localModeEnum A i))

def localRemovers (x:Site n)(B:Finset SiteMode):List (SignedSlot (Slot n)):=
  (List.ofFn fun i:Fin B.card=>Sum.inr (localModeSlot x (localModeEnum B i))).reverse

def localVacuumProjectorWord (x:Site n)(C:Finset SiteMode):List (SignedSlot (Slot n)):=
  (List.ofFn fun i:Fin C.card=>let j:=localModeSlot x (localModeEnum C i)
    [Sum.inl j,Sum.inr j]).flatten

def actualLocalGaugeUnitaryTerm (x:Site n)(r:SU2)(A B C:Finset SiteMode)
    (h:A.card=B.card):PhysicalComparisonTerm (Slot n):=
  ((-1:ℂ)^C.card*(localGaugeMinor r A B h).det,
   localCreators x A++localVacuumProjectorWord x C++localRemovers x B)

def actualLocalGaugeUnitaryTerms (x:Site n)(r:SU2):List (PhysicalComparisonTerm (Slot n)):=by
  classical
  exact
    (Finset.univ:Finset (Finset SiteMode)).toList.flatMap fun A=>
    (Finset.univ:Finset (Finset SiteMode)).toList.flatMap fun B=>
      if h : A.card = B.card then
        (Finset.univ:Finset (Finset SiteMode)).toList.map fun C=>
          actualLocalGaugeUnitaryTerm x r A B C h
      else []

theorem localCreators_length (x : Site n) (A : Finset SiteMode) :
    (localCreators x A).length = A.card := by simp [localCreators]
theorem localRemovers_length (x : Site n) (B : Finset SiteMode) :
    (localRemovers x B).length = B.card := by simp [localRemovers]
theorem localVacuumProjectorWord_length (x : Site n) (C : Finset SiteMode) :
    (localVacuumProjectorWord x C).length = 2*C.card := by
  simp [localVacuumProjectorWord,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const] <;> omega
theorem actualLocalGaugeUnitaryTerm_length (x : Site n) (r : SU2)
    (A B C : Finset SiteMode) (h : A.card = B.card) :
    (actualLocalGaugeUnitaryTerm x r A B C h).2.length ≤ 48 := by
  simp only [actualLocalGaugeUnitaryTerm,List.length_append,
    localCreators_length,localRemovers_length,localVacuumProjectorWord_length]
  have hA : A.card ≤ 12 := by
    simpa [SiteMode] using Finset.card_le_univ A
  have hB : B.card ≤ 12 := by
    simpa [SiteMode] using Finset.card_le_univ B
  have hC : C.card ≤ 12 := by
    simpa [SiteMode] using Finset.card_le_univ C
  omega
end XuGap.ActualCommonTreeGauge851
end
#print axioms XuGap.ActualCommonTreeGauge851.localCreators_length
#print axioms XuGap.ActualCommonTreeGauge851.localRemovers_length
#print axioms XuGap.ActualCommonTreeGauge851.localVacuumProjectorWord_length
#print axioms XuGap.ActualCommonTreeGauge851.actualLocalGaugeUnitaryTerm_length

