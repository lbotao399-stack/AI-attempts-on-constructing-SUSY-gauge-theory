import Step05ActualLiteralHalfCARWholeGrouping432
noncomputable section
namespace XuGap.MagneticFock947
inductive RawComparisonNormal944 where
  | zero | unit | creation | erasure | createErase | eraseCreate
  deriving DecidableEq
open RawComparisonNormal944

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

def originalRawOneModeNormal944 :List Bool→RawComparisonNormal944
  | []=>unit | b::l=>originalRawNormalStep944 b (originalRawOneModeNormal944 l)

end XuGap.MagneticFock947
namespace Step17Source.Occupied.Marked
open CliffordAlgebra OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851 XuGap.MagneticFock947
variable {F:Type*}[DecidableEq F]

def actualOriginalComparisonModeSlot432 (f:F)(b:Bool):SignedSlot F:=
  if b then .inl f else .inr f

def actualOriginalComparisonModeEval432 (f:F):RawComparisonNormal944→ActualComparisonClifford F
  | .zero=>0
  | .unit=>1
  | .creation=>ι actualComparisonQuadratic (signedBasis _ (.inl f))
  | .erasure=>ι actualComparisonQuadratic (signedBasis _ (.inr f))
  | .createErase=>ι actualComparisonQuadratic (signedBasis _ (.inl f))*
      ι actualComparisonQuadratic (signedBasis _ (.inr f))
  | .eraseCreate=>ι actualComparisonQuadratic (signedBasis _ (.inr f))*
      ι actualComparisonQuadratic (signedBasis _ (.inl f))

theorem actualOriginalComparisonModeStep432 (f:F)(b:Bool)(s:RawComparisonNormal944):
    actualOriginalComparisonModeEval432 f (originalRawNormalStep944 b s)=
      ι actualComparisonQuadratic (signedBasis _ (actualOriginalComparisonModeSlot432 f b)) *
        actualOriginalComparisonModeEval432 f s :=by
  let C:=ι (actualComparisonQuadratic (F:=F)) (signedBasis _ (.inl f))
  let A:=ι (actualComparisonQuadratic (F:=F)) (signedBasis _ (.inr f))
  have hC:C*C=0:=actualComparisonCAR_nilsquare (.inl f)
  have hA:A*A=0:=actualComparisonCAR_nilsquare (.inr f)
  have hCA:C*A+A*C=1:=by
    dsimp [C,A]
    rw [actualComparisonCAR_pair]
    norm_num [actualComparisonHalfCAR]
  have hCAC:C*(A*C)=C:=by
    rw [show A*C=1-C*A from eq_sub_of_add_eq' hCA]
    rw [mul_sub,mul_one,←mul_assoc,hC,zero_mul,sub_zero]
  have hACA:A*(C*A)=A:=by
    rw [show C*A=1-A*C from eq_sub_of_add_eq hCA]
    rw [mul_sub,mul_one,←mul_assoc,hA,zero_mul,sub_zero]
  have hCCA:C*(C*A)=0:=by rw [←mul_assoc,hC,zero_mul]
  have hAAC:A*(A*C)=0:=by rw [←mul_assoc,hA,zero_mul]
  cases s <;> cases b <;>
    simp [originalRawNormalStep944,actualOriginalComparisonModeEval432,actualOriginalComparisonModeSlot432,
      ←show C=ι actualComparisonQuadratic (signedBasis _ (.inl f)) from rfl,
      ←show A=ι actualComparisonQuadratic (signedBasis _ (.inr f)) from rfl,hC,hA,hCCA,hAAC,hCAC,hACA]

theorem actualOriginalComparisonModeReduction432 (f:F)(l:List Bool):
    actualComparisonCARWord (l.map (actualOriginalComparisonModeSlot432 f))=
      actualOriginalComparisonModeEval432 f (originalRawOneModeNormal944 l):=by
  induction l with
  | nil=>rfl
  | cons b l ih=>rw [List.map_cons,actualComparisonCARWord,originalRawOneModeNormal944,
      actualOriginalComparisonModeStep432,ih]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOriginalComparisonModeStep432
#print axioms Step17Source.Occupied.Marked.actualOriginalComparisonModeReduction432
