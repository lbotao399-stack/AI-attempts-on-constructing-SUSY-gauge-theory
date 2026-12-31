import ActualFrameFlatProjectedY432
import ActualOrdinaryUnrootedPairY432

/-! Literal original unrooted uniform pair chart from the rooted
actual frame objective. W' preliminary paths are empty after
absorbing their physical transport into the group frame variable;
W' does NOT satisfy rooted preliminary endpoint certificates.
Use the true W certificate only in the exact mixed-form rebind.
No fake root path, no root-star column count. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

def actualOrdinaryPreliminaryTangent432 (W:ActualFramePairRoutes n I J)
    (A:ActualFrameInput n):FrameVec I:=
  fun p=>sumSigned (fun e=>A (e,p.2)) W.root (W.preliminary p.1)

/-- Actual unrooted path integral K(x) before weighted centering.
The true complete pair paths, ordered partners and weights remain. -/
def actualOrdinaryUnrootedPairMean432 (W:ActualFramePairRoutes n I J)
    (A:ActualFrameInput n):FrameVec I:=
  actualFramePairInputMean432 (actualOrdinaryUnrootedFrameTable432 W) A

theorem actualOrdinaryUnrootedPairMeanRead432 (W:ActualFramePairRoutes n I J)
    (A:ActualFrameInput n)(p:FrameSlot I):
    actualOrdinaryUnrootedPairMean432 W A p=
      (∑u:I,∑o:J,W.weight o*
        sumSigned (fun e=>A (e,p.2)) (W.site p.1) (W.pair p.1 u o))/
      (Fintype.card I:ℝ):=by
  simp [actualOrdinaryUnrootedPairMean432,actualFramePairInputMean432,
    actualFramePairInputTangent432,actualOrdinaryUnrootedFrameTable432,sumSigned]

/-- The literal first tangent of a physical pair in the new
coordinates is the old tangent at Z−h(A). No new derivative. -/
theorem actualOrdinaryUnrootedPairTangentRebind432
    (W:ActualFramePairRoutes n I J)(A:ActualFrameInput n)(Z:FrameVec I)
    (x u:I)(o:J)(c:Fin 3):
    actualFrameFullPairTangent432 (actualOrdinaryUnrootedFrameTable432 W) A Z x u o c=
      actualFrameFullPairTangent432 W A (Z-actualOrdinaryPreliminaryTangent432 W A) x u o c:=by
  simp [actualFrameFullPairTangent432,actualFramePairInputTangent432,
    actualOrdinaryUnrootedFrameTable432,actualOrdinaryPreliminaryTangent432,
    sumSigned,Pi.sub_apply]
  ring

theorem actualOrdinaryPreliminaryZero432 (W:ActualFramePairRoutes n I J):
    actualOrdinaryPreliminaryTangent432 W (0:ActualFrameInput n)=0:=by
  funext p
  simp [actualOrdinaryPreliminaryTangent432,
    show (fun e:Link n=>(0:ActualFrameInput n) (e,p.2))=(0:Cochain n) by rfl,
    actualFrameZeroSignedSum432]

/-- Exact mixed Hessian comparison follows termwise BEFORE sum.
The pure frame test direction is unchanged, since its input is 0. -/
theorem actualOrdinaryUnrootedPairMixedRebind432
    (W:ActualFramePairRoutes n I J)(A:ActualFrameInput n)(Z e:FrameVec I):
    actualFrameGradientMixedForm432 (actualOrdinaryUnrootedFrameTable432 W) A Z e=
      actualFrameGradientMixedForm432 W A (Z-actualOrdinaryPreliminaryTangent432 W A) e:=by
  unfold actualFrameGradientMixedForm432
  simp_rw [actualOrdinaryUnrootedPairTangentRebind432]
  rw [actualOrdinaryPreliminaryZero432,sub_zero]
  rfl

/-- Original rooted b equals unrooted K+P h. This is the exact
preliminary cancellation needed for uniform column estimates. -/
theorem actualOrdinaryUnrootedPairMeanRebind432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n):
    actualFramePairInputMean432 W A=
      actualOrdinaryUnrootedPairMean432 W A+
      frameP *ᵥ actualOrdinaryPreliminaryTangent432 W A:=by
  funext p
  rw [Pi.add_apply,actualFrameMeanProjectionRead432,actualOrdinaryUnrootedPairMeanRead432]
  unfold actualFramePairInputMean432 actualOrdinaryPreliminaryTangent432
  simp_rw [actualFramePairInputTangent432,mul_sub,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,←Finset.sum_mul,C.weightNormalized,one_mul,
    Finset.sum_const,nsmul_eq_mul]
  have hp:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  field_simp [hp]
  ring

theorem actualOrdinaryUnrootedPairMeanZero432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n)(c:Fin 3):
    ∑x:I,actualOrdinaryUnrootedPairMean432 W A (x,c)=0:=by
  have hroot:=fun x:I=>congrFun (actualOrdinaryUnrootedPairMeanRebind432 W C A) (x,c)
  have hsum:=congrArg (fun f:I→ℝ=>∑x:I,f x) (funext hroot)
  simp only [Pi.add_apply,actualFrameMeanProjectionRead432,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    actualFramePairInputMeanZero432 W C A c] at hsum
  have hp:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  field_simp [hp] at hsum
  linarith

theorem actualOrdinaryUnrootedMeanProjected432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n):
    frameP *ᵥ actualOrdinaryUnrootedPairMean432 W A=
      actualOrdinaryUnrootedPairMean432 W A:=by
  funext p
  rw [actualFrameMeanProjectionRead432,actualOrdinaryUnrootedPairMeanZero432 W C A p.2,
    zero_div,sub_zero]

theorem actualOrdinaryUnrootedPairMixedSlot432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n)(Z:FrameVec I)(p:FrameSlot I):
    actualFrameGradientMixedForm432 (actualOrdinaryUnrootedFrameTable432 W) A Z
      (Pi.single p 1)=
      (2/(Fintype.card I:ℝ))*((frameP *ᵥ Z) p+actualOrdinaryUnrootedPairMean432 W A p):=by
  rw [actualOrdinaryUnrootedPairMixedRebind432,actualFrameGradientMixedFormSlot432 W C,
    ←actualFrameMeanProjectionRead432,Matrix.mulVec_sub,
    actualOrdinaryUnrootedPairMeanRebind432 W C]
  simp [Pi.add_apply,Pi.sub_apply]
  ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryUnrootedPairMixedSlot432
