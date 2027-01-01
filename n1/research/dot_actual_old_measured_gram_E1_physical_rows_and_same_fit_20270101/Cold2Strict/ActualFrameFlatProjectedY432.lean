import ActualFrameOrderedPairMixedIncidence432
import ActualOldFrameYSmoothFromJoint432
import ActualOldFrameJacobianGauge432

/-! Exact actual current completed flat Y differential. The mixed
physical formula is from the literal unitary pair chord residual;
the projection is the compiled original uniform frame mean. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualFrameMeanMatrixRead432 (Z:FrameVec I)(p:FrameSlot I):
    (frameMeanMatrix *ᵥ Z) p=(∑x:I,Z (x,p.2))/(Fintype.card I:ℝ):=by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  simp [frameMeanMatrix,←Finset.mul_sum,div_eq_mul_inv,mul_comm]

theorem actualFrameMeanProjectionRead432 (Z:FrameVec I)(p:FrameSlot I):
    (frameP *ᵥ Z) p=Z p-(∑x:I,Z (x,p.2))/(Fintype.card I:ℝ):=by
  rw [frameP_eq,Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply,
    actualFrameMeanMatrixRead432]

theorem actualFrameInputMeanProjected432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n):
    frameP *ᵥ actualFramePairInputMean432 W A=actualFramePairInputMean432 W A:=by
  funext p
  rw [actualFrameMeanProjectionRead432,actualFramePairInputMeanZero432 W C A p.2,
    zero_div,sub_zero]

/-- Full actual gradient derivative vector in the actual projected
input Z before completing Y. -/
theorem actualFrameGradientMixedVectorRead432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n)(Z:FrameVec I):
    (fun p:FrameSlot I=>actualFrameGradientMixedForm432 W A Z (Pi.single p 1))=
      (2/(Fintype.card I:ℝ)) • (frameP *ᵥ Z+actualFramePairInputMean432 W A):=by
  funext p
  rw [actualFrameGradientMixedFormSlot432 W C A Z p]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,actualFrameMeanProjectionRead432]

/-- Exact derivative of the genuine current projected equation,
on a physical joint straight direction (A,Z). -/
theorem actualFrameFlatYEntryTangent432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n)(Z:FrameVec I)(p:FrameSlot I):
    HasDerivAt (fun t:ℝ=>actualFrameY (fun _=>1) W (t • A) (t • Z) p)
      ((frameH0 *ᵥ Z + (2:ℝ) • actualFramePairInputMean432 W A) p) 0:=by
  let Zp:FrameVec I:=frameP *ᵥ Z
  let b:FrameVec I:=actualFramePairInputMean432 W A
  let V:FrameVec I:=(2/(Fintype.card I:ℝ)) • (Zp+b)
  have dG:∀q:FrameSlot I,HasDerivAt
      (fun t:ℝ=>actualFrameGradient (fun _=>1) W (t • A) (t • Zp) q) (V q) 0:=by
    intro q
    have h:=actualFrameGradientMixedTangent432 W A Zp (Pi.single q 1)
    have hv:=congrFun (actualFrameGradientMixedVectorRead432 W C A Zp) q
    have hProj:frameP *ᵥ Zp=Zp:=by dsimp [Zp]; rw [Matrix.mulVec_mulVec,frameP_idem]
    rw [hProj] at hv
    rw [hv] at h
    change HasDerivAt (fun t:ℝ=>actualFrameGradient (fun _=>1) W (t • A) (t • Zp) q) (V q) 0 at h
    exact h
  have hGrad:HasDerivAt (fun t:ℝ=>(Fintype.card I:ℝ)*
      ∑q:FrameSlot I,frameP p q*actualFrameGradient (fun _=>1) W
        (t • A) (t • Zp) q)
      ((Fintype.card I:ℝ)*(∑q:FrameSlot I,frameP p q*V q)) 0:=by
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro q _
    exact (dG q).const_mul _
  have hM:HasDerivAt (fun t:ℝ=>t*((1-frameP)*ᵥZ) p)
      (((1-frameP)*ᵥZ) p) 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (((1-frameP)*ᵥZ) p)
  have h:=hGrad.add hM
  have hcard:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have hPV:frameP *ᵥ V=(2/(Fintype.card I:ℝ)) • (Zp+b):=by
    unfold V
    rw [Matrix.mulVec_smul,Matrix.mulVec_add,
      show frameP *ᵥ Zp=Zp by dsimp [Zp]; rw [Matrix.mulVec_mulVec,frameP_idem],
      show frameP *ᵥ b=b from actualFrameInputMeanProjected432 W C A]
  have he:(fun t:ℝ=>actualFrameY (fun _=>1) W (t • A) (t • Z) p)=
      ((fun t:ℝ=>(Fintype.card I:ℝ)*∑q:FrameSlot I,frameP p q*
        actualFrameGradient (fun _=>1) W (t • A) (t • Zp) q)+
        (fun t:ℝ=>t*((1-frameP)*ᵥZ) p)):=by
    funext t
    simp only [actualFrameY,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_smul]
    rfl
  have hv:((frameH0 *ᵥ Z + (2:ℝ) • b) p)=
      (Fintype.card I:ℝ)*(∑q:FrameSlot I,frameP p q*V q)+((1-frameP)*ᵥZ) p:=by
    change (frameH0 *ᵥ Z + (2:ℝ) • b) p=
      (Fintype.card I:ℝ)*(frameP *ᵥ V) p+((1-frameP)*ᵥZ) p
    rw [hPV,frameH0,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Zp]
    field_simp [hcard]
    ring
  rw [←he,←hv] at h
  convert h using 1 <;> rfl

theorem actualFramePairInputMeanZeroInput432 (W:ActualFramePairRoutes n I J):
    actualFramePairInputMean432 W (0:ActualFrameInput n)=0:=by
  funext p
  simp [actualFramePairInputMean432,actualFramePairZeroInputTangent432]

/-- Literal flat actual current Y Jacobian equals its original
completed H0, not an independently provided matrix. -/
theorem actualFrameFlatJacobianEqH0432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W):
    actualFrameJacobian (fun _=>1) W 0 0=frameH0:=by
  ext i j
  let f:=fun z:FrameVec I=>actualFrameY (fun _=>1) W 0 z
  let e:FrameVec I:=Pi.single j 1
  have hD:DifferentiableAt ℝ f 0:=
    (((actualOldFrameYSmooth432 (fun _=>1) W).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
  have ht:HasDerivAt (fun t:ℝ=>t • e) e 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const e
  have hd:=hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  have hi:HasDerivAt (fun t:ℝ=>f (t • e) i) (fderiv ℝ f 0 e i) 0:=
    (ContinuousLinearMap.proj i : FrameVec I→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h:=actualFrameFlatYEntryTangent432 W C 0 e i
  have hT:HasDerivAt (fun t:ℝ=>f (t • e) i) (frameH0 i j) 0:=by
    simpa [f,e,actualFramePairInputMeanZeroInput432,Matrix.mulVec_single_one] using h
  exact hi.unique hT

/-- The actual input derivative unit-column matrix acts by the
true full directional derivative, prior to any fitting. -/
theorem actualFrameInputDerivativeMulVec432
    (U:Config n)(W:ActualFramePairRoutes n I J)(a:ActualFrameInput n)(z:FrameVec I)
    (A:ActualFrameInput n):
    actualFrameInputDerivative U W a z *ᵥ A=
      fderiv ℝ (fun a'=>actualFrameY U W a' z) a A:=by
  have hA:A=∑q:Link n×Fin 3,A q • Pi.single q 1:=by
    funext q
    simp [Pi.single_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  funext p
  unfold Matrix.mulVec dotProduct actualFrameInputDerivative
  conv_rhs=>rw [hA]
  simp [map_sum,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

/-- Exact measured full mixed input slope, not just the directional
slot for one test gradient. -/
theorem actualFrameFlatInputDerivativeMean432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n):
    actualFrameInputDerivative (fun _=>1) W 0 0 *ᵥ A=
      (2:ℝ) • actualFramePairInputMean432 W A:=by
  rw [actualFrameInputDerivativeMulVec432]
  let f:=fun a:ActualFrameInput n=>actualFrameY (fun _=>1) W a 0
  have hD:DifferentiableAt ℝ f 0:=
    (((actualOldFrameYSmooth432 (fun _=>1) W).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) _
  have ht:HasDerivAt (fun t:ℝ=>t • A) A 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const A
  have hd:=hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  funext i
  have hi:HasDerivAt (fun t:ℝ=>f (t • A) i) (fderiv ℝ f 0 A i) 0:=
    (ContinuousLinearMap.proj i : FrameVec I→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h:=actualFrameFlatYEntryTangent432 W C A 0 i
  have hT:HasDerivAt (fun t:ℝ=>f (t • A) i)
      (((2:ℝ) • actualFramePairInputMean432 W A) i) 0:=by
    simpa [f,Matrix.mulVec_zero] using h
  exact hi.unique hT

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameFlatJacobianEqH0432
#print axioms Step17Source.Occupied.HardTwo.actualFrameFlatInputDerivativeMean432
