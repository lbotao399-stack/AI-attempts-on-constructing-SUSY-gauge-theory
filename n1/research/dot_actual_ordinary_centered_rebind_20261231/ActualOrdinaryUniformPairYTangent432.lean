import ActualOrdinaryUnrootedPairMixedRebind432

/-! Original §9.3 actual unrooted uniform Y, with p0/2
normalization. Its true flat Hessian is identity, and mixed slope
is the true ordered-pair average K. Not the rooted H0=I+P,
and never a fictitious unrooted preliminary certificate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualOrdinaryUniformYEntryTangent432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n)(Z:FrameVec I)(p:FrameSlot I):
    HasDerivAt (fun t:ℝ=>actualOrdinaryUniformFrameY432 (fun _=>1) W
      (t • A) (t • Z) p)
      ((Z+actualOrdinaryUnrootedPairMean432 W A) p) 0:=by
  let W':=actualOrdinaryUnrootedFrameTable432 W
  let Zp:FrameVec I:=frameP *ᵥ Z
  let K:FrameVec I:=actualOrdinaryUnrootedPairMean432 W A
  let V:FrameVec I:=(2/(Fintype.card I:ℝ)) • (Zp+K)
  have hProj:frameP *ᵥ Zp=Zp:=by
    dsimp [Zp]; rw [Matrix.mulVec_mulVec,frameP_idem]
  have dG:∀q:FrameSlot I,HasDerivAt
      (fun t:ℝ=>actualFrameGradient (fun _=>1) W' (t • A) (t • Zp) q)
      (V q) 0:=by
    intro q
    have h:=actualFrameGradientMixedTangent432 W' A Zp (Pi.single q 1)
    have hm:=actualOrdinaryUnrootedPairMixedSlot432 W C A Zp q
    rw [hProj] at hm
    change actualFrameGradientMixedForm432 W' A Zp (Pi.single q 1)=_ at hm
    rw [hm] at h
    simpa [actualFrameGradient,V,Zp,K,Pi.smul_apply,Pi.add_apply,smul_eq_mul] using h
  have hGrad:HasDerivAt (fun t:ℝ=>((Fintype.card I:ℝ)/2)*
      ∑q:FrameSlot I,frameP p q*actualFrameGradient (fun _=>1) W'
        (t • A) (t • Zp) q)
      (((Fintype.card I:ℝ)/2)*(∑q:FrameSlot I,frameP p q*V q)) 0:=by
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro q _
    exact (dG q).const_mul _
  have hM:HasDerivAt (fun t:ℝ=>t*((1-frameP)*ᵥZ) p)
      (((1-frameP)*ᵥZ) p) 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (((1-frameP)*ᵥZ) p)
  have h:=hGrad.add hM
  have hp:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have hPV:frameP *ᵥ V=(2/(Fintype.card I:ℝ)) • (Zp+K):=by
    unfold V
    rw [Matrix.mulVec_smul,Matrix.mulVec_add,hProj,
      show frameP *ᵥ K=K from actualOrdinaryUnrootedMeanProjected432 W C A]
  convert h using 1
  · funext t
    simp [actualOrdinaryUniformFrameY432,W',Zp,Matrix.mulVec_smul,
      Matrix.mulVec,dotProduct,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  · change (Z+K) p=((Fintype.card I:ℝ)/2)*(frameP *ᵥ V) p+((1-frameP)*ᵥZ) p
    rw [hPV,Matrix.sub_mulVec,Matrix.one_mulVec]
    simp [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Zp]
    field_simp [hp]
    ring

theorem actualOrdinaryUniformYSmoothed432 (U:Config n)(W:ActualFramePairRoutes n I J):
    ContDiff ℝ ⊤ (Function.uncurry (actualOrdinaryUniformFrameY432 U W)):=by
  have hP:ContDiff ℝ ⊤ (fun z:FrameVec I=>(frameP:Matrix (FrameSlot I) (FrameSlot I) ℝ)*ᵥz):=by
    apply contDiff_pi.mpr
    intro i
    unfold Matrix.mulVec dotProduct
    apply ContDiff.sum
    intro j _
    exact contDiff_const.mul (contDiff_apply j)
  have hG:ContDiff ℝ ⊤ (fun az:ActualFrameInput n×FrameVec I=>
      actualFrameGradient U (actualOrdinaryUnrootedFrameTable432 W) az.1 (frameP *ᵥ az.2)):=
    (actualFrameGradientSmooth432 U _).comp
      (contDiff_fst.prodMk (hP.comp contDiff_snd))
  have hM:ContDiff ℝ ⊤ (fun z:FrameVec I=>(1-frameP:Matrix (FrameSlot I) (FrameSlot I) ℝ)*ᵥz):=by
    apply contDiff_pi.mpr
    intro i
    unfold Matrix.mulVec dotProduct
    apply ContDiff.sum
    intro j _
    exact contDiff_const.mul (contDiff_apply j)
  exact (contDiff_const.smul (hP.comp hG)).add (hM.comp contDiff_snd)

def actualOrdinaryUniformFrameJacobian432
    (U:Config n)(W:ActualFramePairRoutes n I J)(a:ActualFrameInput n)(z:FrameVec I):
    Matrix (FrameSlot I) (FrameSlot I) ℝ:=
  fun i j=>fderiv ℝ (actualOrdinaryUniformFrameY432 U W a) z (Pi.single j 1) i

/-- Genuine unrooted actual completed flat Y Hessian = I. -/
theorem actualOrdinaryUniformFrameJacobianFlat432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W):
    actualOrdinaryUniformFrameJacobian432 (fun _=>1) W 0 0=1:=by
  ext i j
  let f:=fun z:FrameVec I=>actualOrdinaryUniformFrameY432 (fun _=>1) W 0 z
  let e:FrameVec I:=Pi.single j 1
  have hD:DifferentiableAt ℝ f 0:=
    (((actualOrdinaryUniformYSmoothed432 (fun _=>1) W).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
  have ht:HasDerivAt (fun t:ℝ=>t • e) e 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const e
  have hd:=hD.hasFDerivAt.comp_hasDerivAt_of_eq ht (by simp)
  have hi:HasDerivAt (fun t:ℝ=>f (t • e) i) (fderiv ℝ f 0 e i) 0:=
    (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt 0 hd
  have h:=actualOrdinaryUniformYEntryTangent432 W C 0 e i
  have hT:HasDerivAt (fun t:ℝ=>f (t • e) i) ((1:Matrix (FrameSlot I) (FrameSlot I) ℝ) i j) 0:=by
    simpa [f,e,actualOrdinaryUnrootedPairMean432,actualFramePairInputMeanZeroInput432,
      Matrix.one_apply,Pi.single_apply] using h
  exact hi.unique hT

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryUniformFrameJacobianFlat432
