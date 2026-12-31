import ActualOriginalE2RawDensityMarkSplit
import ActualOriginalE1CenteredDeletion

/-! Literal full ordered field/ket phase of old marked singleton
and triple. The phase of the entire retained follower is common;
the triple's relative ket phase is minus the singleton's.
No extra phase on a selected Wick subcomponent. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def actualOldFockListRead (U:Config n)(l:List (Test (Slot n))):ℂ:=
  fockForm (reference n) (actWord (slotX n) l (original U))

theorem actualOldCenteredListRead (e:Even n)(U:Config n)
    (l:List (Test (Slot n))):
    centeredField U (letters l)=Complex.I^l.length*actualOldFockListRead U l:=by
  let f:Fin l.length→Test (Slot n):=l.get
  have he:List.ofFn f=l:=List.ofFn_get l
  rw [←he,letters_blade,originalCenteredFieldMatrixElement e U]
  rw [he]
  rfl

theorem actualOldSingletonMarkFockOrder (e:Even n)(U:Config n)
    (u:Test (Slot n))(l:List (Test (Slot n))):
    centeredField U (gen u*letters l)=
      Complex.I^l.length*(Complex.I*actualOldFockListRead U (u::l)):=by
  rw [←letters_cons,actualOldCenteredListRead e]
  simp only [List.length_cons,pow_succ,mul_assoc]

theorem actualOldTripleMarkFockOrder (e:Even n)(U:Config n)
    (u v w:Test (Slot n))(l:List (Test (Slot n))):
    centeredField U (gen u*gen v*gen w*letters l)=
      Complex.I^l.length*((-Complex.I)*actualOldFockListRead U (u::v::w::l)):=by
  simp only [mul_assoc,←letters_cons,actualOldCenteredListRead e]
  rw [show (u::v::w::l).length=l.length+3 by simp]
  rw [pow_add,show Complex.I^3=(-Complex.I) by
    rw [pow_succ,pow_two,Complex.I_mul_I,neg_one_mul]]
  ring

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldTripleMarkFockOrder
