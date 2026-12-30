import OriginalActualFlaggedCorrectionOwner851
import Mathlib.Tactic

/-! Exact original occupied scalar reset and nested mask enlargement.
A protected formula is defined only on its true good domain. The
forced correction cannot evaluate it on a bad chart, and every
nonzero added occurrence has a genuine original flag witness in its
complete enlarged support. Positive log sign is the occupied convention. -/
namespace XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {Site:Type}

def ActualGood (flags X:Finset Site):Prop:=Disjoint flags X

theorem actualGoodRestrict {flags X Y:Finset Site}(h: X⊆Y)(g:ActualGood flags Y):
    ActualGood flags X:=Disjoint.mono_right h g

def actualMaskedFormula (flags X:Finset Site)(f:ActualGood flags X→ℂ):ℂ:=by
  classical exact if h:ActualGood flags X then f h else 0

def actualEnlargedFormula (flags X Y:Finset Site)(hXY:X⊆Y)(f:ActualGood flags X→ℂ):ℂ:=by
  classical exact if h:ActualGood flags Y then f (actualGoodRestrict hXY h) else 0

def actualMaskCorrection (flags X Y:Finset Site)(f:ActualGood flags X→ℂ):ℂ:=by
  classical
  exact if h:ActualGood flags X then
    if ActualGood flags Y then 0 else f h
    else 0

theorem actualNestedMaskReturn (flags X Y:Finset Site)(hXY:X⊆Y)(f:ActualGood flags X→ℂ):
    actualMaskedFormula flags X f=
      actualEnlargedFormula flags X Y hXY f+actualMaskCorrection flags X Y f:=by
  classical
  by_cases hy:ActualGood flags Y
  · have hx:=actualGoodRestrict hXY hy
    simp [actualMaskedFormula,actualEnlargedFormula,actualMaskCorrection,hx,hy]
  · by_cases hx:ActualGood flags X
    · simp [actualMaskedFormula,actualEnlargedFormula,actualMaskCorrection,hx,hy]
    · simp [actualMaskedFormula,actualEnlargedFormula,actualMaskCorrection,hx,hy]

theorem actualMaskCorrectionFlag (flags X Y:Finset Site)(f:ActualGood flags X→ℂ)
    (hn:actualMaskCorrection flags X Y f≠0):∃x∈flags,x∈Y:=by
  classical
  have hy:¬ActualGood flags Y:=by
    intro hy
    apply hn
    by_cases hx:ActualGood flags X <;> simp [actualMaskCorrection,hx,hy]
  exact Finset.not_disjoint_iff.mp hy

def actualScalarCorrection (flags X:Finset Site)(c:ℂ):ℂ:=by
  classical exact if ActualGood flags X then 0 else -c

theorem actualPositiveLogScalarReturn (flags X:Finset Site)(f:ActualGood flags X→ℂ)(c:ℂ):
    actualMaskedFormula flags X f=c+
      actualMaskedFormula flags X (fun g=>f g-c)+actualScalarCorrection flags X c:=by
  classical
  by_cases h:ActualGood flags X <;> simp [actualMaskedFormula,actualScalarCorrection,h]

theorem actualScalarCorrectionFlag (flags X:Finset Site)(c:ℂ)(hn:actualScalarCorrection flags X c≠0):
    ∃x∈flags,x∈X:=by
  classical
  have h:¬ActualGood flags X:=by
    intro h;exact hn (by simp [actualScalarCorrection,h])
  exact Finset.not_disjoint_iff.mp h

theorem actualFlagCorrectionMeetsOld {F:Type}(B:F→Finset Site)(flags X:Finset Site)
    (hcover:∀x∈flags,∃f,x∈B f)(hflag:∃x∈flags,x∈X):
    ∃f,¬Disjoint (B f) X:=by
  obtain ⟨x,hx,hs⟩:=hflag
  obtain ⟨f,hf⟩:=hcover x hx
  exact ⟨f,fun hd=>(Finset.disjoint_left.mp hd) hf hs⟩

theorem actualScalarLedger {R:Type}[Fintype R](flags:Finset Site)(X:R→Finset Site)
    (f:∀r,ActualGood flags (X r)→ℂ)(c:R→ℂ):
    (∑r:R,actualMaskedFormula flags (X r) (f r))=(∑r:R,c r)+
      (∑r:R,actualMaskedFormula flags (X r) (fun g=>f r g-c r))+
      ∑r:R,actualScalarCorrection flags (X r) (c r):=by
  calc
    _=∑r:R,(c r+actualMaskedFormula flags (X r) (fun g=>f r g-c r)+actualScalarCorrection flags (X r) (c r)):=
      Finset.sum_congr rfl (fun r _=>actualPositiveLogScalarReturn flags (X r) (f r) (c r))
    _=_:=by simp only [Finset.sum_add_distrib]

end
end XuGap.ActualFlaggedCorrectionOwner851
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualNestedMaskReturn
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualMaskCorrectionFlag
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualPositiveLogScalarReturn
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualScalarCorrectionFlag
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualFlagCorrectionMeetsOld
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualScalarLedger
