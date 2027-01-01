import XuGap.OriginalRawComparisonCAR944

/-! Actual original comparison word at one complete canonical mode.
Raw repetitions reduce by exact CAR to one of six cases with no
factorial growth. Distinct-mode grouping is performed before this
reduction, with original support retained externally. -/
namespace XuGap.MagneticFock947
noncomputable section
variable {n:ℕ}
inductive RawComparisonNormal944 where
  | zero | unit | creation | erasure | createErase | eraseCreate
  deriving DecidableEq
open RawComparisonNormal944

def originalRawNormalRead944 (i:Fin n):RawComparisonNormal944→RawComparisonOp n
  | zero=>0 | unit=>1 | creation=>createLinear i | erasure=>annihilateLinear i
  | createErase=>createLinear i*annihilateLinear i
  | eraseCreate=>annihilateLinear i*createLinear i

def originalRawNormalStep944 : Bool→RawComparisonNormal944→RawComparisonNormal944
  | _,zero=>zero
  | true,unit=>creation
  | false,unit=>erasure
  | true,creation=>zero
  | false,creation=>eraseCreate
  | true,erasure=>createErase
  | false,erasure=>zero
  | true,createErase=>zero
  | false,createErase=>erasure
  | true,eraseCreate=>creation
  | false,eraseCreate=>zero

theorem originalRawNormalStepRead944 (i:Fin n) (b:Bool) (k:RawComparisonNormal944):
    originalRawNormalRead944 i (originalRawNormalStep944 b k)=
      originalRawComparisonLetter944 i b*originalRawNormalRead944 i k:=by
  cases b <;> cases k <;>
    simp [originalRawNormalRead944,originalRawNormalStep944,originalRawComparisonLetter944,
      originalRawCreateSquare944,originalRawEraseSquare944,←mul_assoc,originalRawCreateTriple944,originalRawEraseTriple944]

def originalRawOneModeWord944 (i:Fin n):List Bool→RawComparisonOp n
  | []=>1 | b::l=>originalRawComparisonLetter944 i b*originalRawOneModeWord944 i l

def originalRawOneModeNormal944 :List Bool→RawComparisonNormal944
  | []=>unit | b::l=>originalRawNormalStep944 b (originalRawOneModeNormal944 l)

theorem originalRawOneModeReduction944 (i:Fin n) (l:List Bool):
    originalRawOneModeWord944 i l=originalRawNormalRead944 i (originalRawOneModeNormal944 l):=by
  induction l with
  | nil=>rfl
  | cons b l ih=>simp only [originalRawOneModeWord944,originalRawOneModeNormal944,ih,originalRawNormalStepRead944]

/-- Actual antisymmetric same-mode comparison symbol. The unit
contact is the symmetric half, not a centered-letter zero. -/
def originalRawAntiPair944 (i:Fin n):RawComparisonOp n:=
  (1/2:ℂ) • (createLinear i*annihilateLinear i-annihilateLinear i*createLinear i)

theorem originalRawCreateEraseAnti944 (i:Fin n):
    createLinear i*annihilateLinear i=originalRawAntiPair944 i+(1/2:ℂ) • (1:RawComparisonOp n):=by
  unfold originalRawAntiPair944
  have h:=mode_car_linear i i
  simp only [if_true] at h
  rw [←h,smul_sub,smul_add]
  module

theorem originalRawEraseCreateAnti944 (i:Fin n):
    annihilateLinear i*createLinear i= -originalRawAntiPair944 i+(1/2:ℂ) • (1:RawComparisonOp n):=by
  unfold originalRawAntiPair944
  have h:=mode_car_linear i i
  simp only [if_true] at h
  rw [←h,smul_sub,smul_add]
  module

#print axioms originalRawNormalStepRead944
#print axioms originalRawOneModeReduction944
#print axioms originalRawCreateEraseAnti944
#print axioms originalRawEraseCreateAnti944
end
end XuGap.MagneticFock947
