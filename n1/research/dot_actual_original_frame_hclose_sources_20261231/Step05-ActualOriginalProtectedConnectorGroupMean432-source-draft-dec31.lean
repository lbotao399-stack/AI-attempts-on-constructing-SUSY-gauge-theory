import Step05ActualOriginalFrameGroupMinimum432
import ActualFirstProtectedPredictorReadAgreement432
import OriginalActualPredictorTrueMean851
import Step05ActualFirstProtectedMeanRadicand432

/-! Literal current protected rooted connector, actual compact-group
sample dictionary and actual quaternion normalization. Prove relative
mean bound against arbitrary true raw crossing v without refitting. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualPredictorTrueMean851
open scoped BigOperators Matrix InnerProductSpace
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstProtectedRootFrameGroup432 (U:Config n)(root:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):SU2:=
  (actualFrameCorrectionGroup432 z r0)⁻¹*actualFrameCorrectionGroup432 z x*
    signedTransport (actualFramePhysicalField432 U a) root (actualOrderedLiftRoute σ (lift x))

theorem actualFirstProtectedRootFrameGroupRead432 (U:Config n)(root:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):
    fundamental (actualFirstProtectedRootFrameGroup432 U root lift σ a z r0 x)=
      actualFirstProtectedRootFrameMatrix432 U root lift σ a z r0 x:=by
  simp only [actualFirstProtectedRootFrameGroup432,actualFirstProtectedRootFrameMatrix432,
    actualFrameCorrectionGroup432,fund_mul,←actualFrameExpGroupNeg432,
    actualFrameExpGroupMatrix,←actualFramePathGroupPhysical432,actualFramePathGroupRead432]

theorem actualFirstProtectedRootFrameInverseGroupRead432 (U:Config n)(root:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):
    fundamental ((actualFirstProtectedRootFrameGroup432 U root lift σ a z r0 x)⁻¹)=
      actualFirstProtectedRootFrameInverse432 U root lift σ a z r0 x:=by
  simp only [actualFirstProtectedRootFrameGroup432,actualFirstProtectedRootFrameInverse432,
    actualFrameCorrectionGroup432,mul_inv_rev,inv_inv,fund_mul,←actualFrameExpGroupNeg432,
    actualFrameExpGroupMatrix,←actualSignedTransportReverse432,
    ←actualFramePathGroupPhysical432,actualFramePathGroupRead432,mul_assoc]

def actualFirstProtectedConnectorGroup432 (U:Config n)(rootL rootR:Site n)
    (lift:I→LiftVector)(σL σR:FrameOrder)(a:ActualFrameInput n)(zL zR:FrameVec I)
    (r0:I)(L J:ℕ)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I)
    (d:ActualFirstVariableOffsetChoice L J):SU2:=
  actualFirstProtectedRootFrameGroup432 U rootL lift σL a zL r0 (member d)*
  signedTransport (actualFramePhysicalField432 U a)
    (endSigned rootL (canonicalRoute (actualFirstVariableOffset L J d)))
    (List.replicate L (.inl axis))*
  (actualFirstProtectedRootFrameGroup432 U rootR lift σR a zR r0 (member d))⁻¹

theorem actualFirstProtectedConnectorGroupRead432 (U:Config n)(rootL rootR:Site n)
    (lift:I→LiftVector)(σL σR:FrameOrder)(a:ActualFrameInput n)(zL zR:FrameVec I)
    (r0:I)(L J:ℕ)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I)
    (d:ActualFirstVariableOffsetChoice L J):
    fundamental (actualFirstProtectedConnectorGroup432 U rootL rootR lift σL σR
      a zL zR r0 L J axis member d)=
    actualFirstProtectedRootFrameMatrix432 U rootL lift σL a zL r0 (member d)*
    actualFramePathMatrix U a (endSigned rootL (canonicalRoute (actualFirstVariableOffset L J d)))
      (List.replicate L (.inl axis))*
    actualFirstProtectedRootFrameInverse432 U rootR lift σR a zR r0 (member d):=by
  simp only [actualFirstProtectedConnectorGroup432,fund_mul,
    actualFirstProtectedRootFrameGroupRead432,actualFirstProtectedRootFrameInverseGroupRead432,
    ←actualFramePathGroupPhysical432,actualFramePathGroupRead432]

theorem actualFirstProtectedMeanAsGroupSum432 (U:Config n)(rootL rootR:Site n)
    (lift:I→LiftVector)(σL σR:FrameOrder)(a:ActualFrameInput n)(zL zR:FrameVec I)
    (r0:I)(L J:ℕ)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I):
    actualFirstProtectedConnectorMean432 U rootL rootR lift σL σR a zL zR
      r0 L J axis member=
    (1/(L:ℂ)^(4*J)) • ∑d:ActualFirstVariableOffsetChoice L J,
      fundamental (actualFirstProtectedConnectorGroup432 U rootL rootR lift σL σR
        a zL zR r0 L J axis member d):=by
  unfold actualFirstProtectedConnectorMean432
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [actualFirstProtectedConnectorGroupRead432]

/-- Quaternion matrix form of literal compact group, no independent
sample normalization. -/
theorem actualFundamentalQVec432 (u:SU2):
    fundamental u=quat (qvec u 0) (qvec u 1) (qvec u 2) (qvec u 3):=by
  have hf:=fundamental_form u
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quat,qvec] <;>
    first | rfl | simpa using congrArg (fun A:Mat2=>(A 1 0).re) hf |
      simpa using congrArg (fun A:Mat2=>(A 1 0).im) hf |
      simpa using congrArg (fun A:Mat2=>(A 1 1).re) hf |
      simpa using congrArg (fun A:Mat2=>(A 1 1).im) hf

variable {D:Type}[Fintype D]

/-- Matrix sum and quaternion sum are exactly the same real-linear
map over the actual finite sample bank. -/
theorem actualWeightedFundamentalAvg432(X:D→SU2)(w:D→ℝ):
    (∑d:D,(w d:ℂ) • fundamental (X d))=
      quat (actualAvg X w 0) (actualAvg X w 1)
        (actualAvg X w 2) (actualAvg X w 3):=by
  simp_rw [actualFundamentalQVec432]
  unfold actualAvg
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quat,Matrix.smul_apply,Finset.sum_apply,PiLp.smul_apply,PiLp.sum_apply,
      Complex.ofReal_mul,Complex.ofReal_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_mul,mul_add,mul_sub,Finset.sum_neg_distrib] <;> ring

theorem actualQuatTraceRadius432 (z:QSpace):
    Real.sqrt ((Matrix.trace (star (quat (z 0) (z 1) (z 2) (z 3))*
      quat (z 0) (z 1) (z 2) (z 3))).re/2)=‖z‖:=by
  have h:((Matrix.trace (star (quat (z 0) (z 1) (z 2) (z 3))*
      quat (z 0) (z 1) (z 2) (z 3))).re/2)=‖z‖^2:=by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
    simp [quat,Matrix.star_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.mul_re,Complex.add_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [h,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem actualWeightedMatrixNormalizedGroup432(X:D→SU2)(w:D→ℝ)
    (hz:actualAvg X w≠0):
    actualFirstProtectedNormalizedMean432 (∑d:D,(w d:ℂ) • fundamental (X d))=
      fundamental (normalizedGroup (actualAvg X w) hz):=by
  rw [actualWeightedFundamentalAvg432,actualFirstProtectedNormalizedMean432,
    actualQuatTraceRadius432,actualFundamentalQVec432,normalizedGroupRead,normalizedVector]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quat,Matrix.smul_apply,PiLp.smul_apply] <;> ring

/-- Actual true mean near a true raw crossing reference v, using
nearest sphere point on the same average, no new fitted variable. -/
theorem actualWeightedMeanRelative432(X:D→SU2)(w:D→ℝ)(hw:∀d,0≤w d)
    (hs:∑d,w d=1)(v:SU2)(e:ℝ)(he:0≤e)(hsmall:e<1)
    (hclose:∀d,chord (X d*v⁻¹)≤e):
    ∃hz:actualAvg X w≠0,
      actualFirstProtectedNormalizedMean432 (∑d:D,(w d:ℂ) • fundamental (X d))=
        fundamental (normalizedGroup (actualAvg X w) hz)∧
      chord (normalizedGroup (actualAvg X w) hz*v⁻¹)≤2*e:=by
  let A:=actualAvg X w
  have ha:A-qvec v=∑d:D,w d • (qvec (X d)-qvec v):=by
    unfold A actualAvg
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hs,one_smul]
  have hA:‖A-qvec v‖≤e:=by
    rw [ha]
    calc
      _≤∑d:D,‖w d • (qvec (X d)-qvec v)‖:=norm_sum_le _ _
      _≤∑d:D,w d*e:=by
        apply Finset.sum_le_sum
        intro d _
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw d),relativeChordEuclidean]
        exact mul_le_mul_of_nonneg_left (hclose d) (hw d)
      _=e:=by rw [←Finset.sum_mul,hs,one_mul]
  have hz:actualAvg X w≠0:=by
    intro hh;change A=0 at hh
    rw [hh,zero_sub,norm_neg,qvecNorm] at hA
    linarith
  refine ⟨hz,actualWeightedMatrixNormalizedGroup432 X w hz,?_⟩
  have hn:=normalizedNearest A hz v
  rw [norm_sub_rev] at hn
  rw [←relativeChordEuclidean]
  calc
    _=‖(qvec (normalizedGroup A hz)-A)+(A-qvec v)‖:=by congr 1;abel
    _≤_:=norm_add_le _ _
    _≤2*e:=by linarith

/-- Same original actual multiplicity over all ordered offsets; no
resampling or distinct-site collapse. -/
theorem actualFirstProtectedConnectorRelativeMean432
    (U:Config n)(rootL rootR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (a:ActualFrameInput n)(zL zR:FrameVec I)(r0:I)(L J:ℕ)(hL:0<L)
    (axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I)
    (v:SU2)(e:ℝ)(he:0≤e)(hsmall:e<1)
    (hclose:∀d,chord (actualFirstProtectedConnectorGroup432 U rootL rootR
      lift σL σR a zL zR r0 L J axis member d*v⁻¹)≤e):
    ∃Q:SU2,
      actualFirstProtectedNormalizedMean432
        (actualFirstProtectedConnectorMean432 U rootL rootR lift σL σR a zL zR
          r0 L J axis member)=fundamental Q∧chord (Q*v⁻¹)≤2*e:=by
  let D:=ActualFirstVariableOffsetChoice L J
  let X:D→SU2:=actualFirstProtectedConnectorGroup432 U rootL rootR lift σL σR
    a zL zR r0 L J axis member
  let w:D→ℝ:=fun _=>1/(L:ℝ)^(4*J)
  have hCard:=actualFirstProtectedOffsetCard432 L J
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hs:∑d:D,w d=1:=by
    simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,D,hCard,Nat.cast_pow]
    field_simp
  have hw:∀d,0≤w d:=by intro d;unfold w;positivity
  obtain ⟨hz,hread,hprice⟩:=actualWeightedMeanRelative432 X w hw hs v e he hsmall hclose
  refine ⟨normalizedGroup (actualAvg X w) hz,?_,hprice⟩
  rw [actualFirstProtectedMeanAsGroupSum432]
  change actualFirstProtectedNormalizedMean432 ((1/(L:ℂ)^(4*J)) •
    ∑d:D,fundamental (X d))=_
  rw [Finset.smul_sum]
  simpa only [w,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
    Complex.ofReal_natCast] using hread

/-- The raw sample uses the exact original left/right axial paths
and the same actual physical L-link connector without corrections. -/
def actualFirstRawProtectedConnectorGroup432
    (U:Config n)(rootL rootR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (a:ActualFrameInput n)(L J:ℕ)(axis:Fin 4)
    (member:ActualFirstVariableOffsetChoice L J→I)(d:ActualFirstVariableOffsetChoice L J):SU2:=
  let V:=actualFramePhysicalField432 U a
  signedTransport V rootL (actualOrderedLiftRoute σL (lift (member d)))*
    signedTransport V (endSigned rootL (canonicalRoute (actualFirstVariableOffset L J d)))
      (List.replicate L (.inl axis))*
    (signedTransport V rootR (actualOrderedLiftRoute σR (lift (member d))))⁻¹

/-- Exact connector correction bound against the same actual raw tree
crossing v: both frame corrections and the one raw route discrepancy.
The raw discrepancy is then supplied by actual local same-lift faces. -/
theorem actualFirstProtectedConnectorCorrectionCap432
    (U:Config n)(rootL rootR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (a:ActualFrameInput n)(zL zR:FrameVec I)(r0:I)(L J:ℕ)(axis:Fin 4)
    (member:ActualFirstVariableOffsetChoice L J→I)(d:ActualFirstVariableOffsetChoice L J)
    (v:SU2)(eL eR eRaw:ℝ)
    (hL:chord ((actualFrameCorrectionGroup432 zL r0)⁻¹*
      actualFrameCorrectionGroup432 zL (member d))≤eL)
    (hR:chord ((actualFrameCorrectionGroup432 zR r0)⁻¹*
      actualFrameCorrectionGroup432 zR (member d))≤eR)
    (hRaw:chord (actualFirstRawProtectedConnectorGroup432 U rootL rootR lift σL σR
      a L J axis member d*v⁻¹)≤eRaw):
    chord (actualFirstProtectedConnectorGroup432 U rootL rootR lift σL σR
      a zL zR r0 L J axis member d*v⁻¹)≤eL+eRaw+eR:=by
  let gL:=(actualFrameCorrectionGroup432 zL r0)⁻¹*actualFrameCorrectionGroup432 zL (member d)
  let gR:=(actualFrameCorrectionGroup432 zR r0)⁻¹*actualFrameCorrectionGroup432 zR (member d)
  let R:=actualFirstRawProtectedConnectorGroup432 U rootL rootR lift σL σR a L J axis member d
  have he:actualFirstProtectedConnectorGroup432 U rootL rootR lift σL σR
      a zL zR r0 L J axis member d=gL*R*gR⁻¹:=by
    unfold actualFirstProtectedConnectorGroup432 actualFirstProtectedRootFrameGroup432
      actualFirstRawProtectedConnectorGroup432 gL gR R
    group
  rw [he]
  have h0:=XuGap.ActualRepairPathCompatibility851.relativeChordMul gL R 1 v
  have h1:=XuGap.ActualRepairPathCompatibility851.relativeChordMul (gL*R) gR⁻¹ v 1
  simp only [one_mul,mul_one,inv_one,XuGap.ActualRepairPathCompatibility851.chordInv] at h0 h1
  exact h1.trans (by linarith [h0,hL,hR,hRaw])

/-- Exact selected actual mean predictor Q, same coarse physical
discrepancy and actual raw crossing v. This is the original crossing
plateau chord estimate, not a new gauge fitting. The supplied Q
matrix read must be its literal actual protected branch. -/
theorem actualFirstProtectedCrossingPlateau432
    (U:Config n)(rootL rootR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (a:ActualFrameInput n)(zL zR:FrameVec I)(r0:I)(L J:ℕ)(hL:0<L)
    (axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I)
    (v Ue Q:SU2)(e τdisc d0:ℝ)(he:0≤e)(hsmall:e<1)
    (hclose:∀d,chord (actualFirstProtectedConnectorGroup432 U rootL rootR
      lift σL σR a zL zR r0 L J axis member d*v⁻¹)≤e)
    (hPredictorRead:actualFirstProtectedNormalizedMean432
      (actualFirstProtectedConnectorMean432 U rootL rootR lift σL σR a zL zR
        r0 L J axis member)=fundamental Q)
    (hDisc:chord (Ue*Q⁻¹)≤τdisc)(hcap:2*e+τdisc≤d0):
    chord (v*Ue⁻¹)≤d0:=by
  obtain ⟨Q',hread,hprice⟩:=actualFirstProtectedConnectorRelativeMean432
    U rootL rootR lift σL σR a zL zR r0 L J hL axis member v e he hsmall hclose
  have hq:Q'=Q:=XuGap.ActualSU2HaarU01.mat_injective (hread.symm.trans hPredictorRead)
  rw [hq] at hprice
  have h0:chord (v*Q⁻¹)≤2*e:=by
    simpa [mul_inv_rev,XuGap.ActualRepairPathCompatibility851.chordInv] using
      (show chord ((Q*v⁻¹)⁻¹)≤2*e by rw [XuGap.ActualRepairPathCompatibility851.chordInv];exact hprice)
  have h1:chord (Q*Ue⁻¹)≤τdisc:=by
    simpa [mul_inv_rev,XuGap.ActualRepairPathCompatibility851.chordInv] using
      (show chord ((Ue*Q⁻¹)⁻¹)≤τdisc by rw [XuGap.ActualRepairPathCompatibility851.chordInv];exact hDisc)
  have h:=nativeChordMul (v*Q⁻¹) (Q*Ue⁻¹)
  have hh:(v*Q⁻¹)*(Q*Ue⁻¹)=v*Ue⁻¹:=by group
  rw [hh] at h
  exact h.trans (by linarith)

end Step17Source.Occupied.HardTwo
