import Step05ActualOriginalLocalSameLiftFrameGuard432
import ActualFramePairChordSquare432

/-! Literal actual original exp-coordinate complete pair objective,
underlying physical held gauge, and minimizing frame value bound.
No new trial law, no derivative of a selector. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

/-- Actual entire i-Pauli exponential inverse, exact compact group. -/
theorem actualFrameExpGroupNeg432(v:Fin 3→ℝ):
    actualFrameExpGroup (fun c => -v c)=(actualFrameExpGroup v)⁻¹:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup (fun c=>-v c))=
    fundamental ((actualFrameExpGroup v)⁻¹)
  rw [fund_inv,actualFrameExpGroupMatrix,actualFrameExpGroupMatrix,
    actualFrameExpQuat,actualFrameExpQuat]
  simp only [neg_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quat,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      Complex.conj_add,Complex.conj_mul] <;> push_cast <;> ring

/-- EXACT physical held field from actual numerical coordinates, no
independent sampling of a second physical gauge background. -/
def actualFramePhysicalField432 (U:Config n)(a:ActualFrameInput n):Config n:=
  fun l=>actualFrameExpGroup (fun c=>a (l,c))*U l

theorem actualFrameStepGroupPhysical432 (U:Config n)(a:ActualFrameInput n)
    (x:Site n)(s:Step):actualFrameStepGroup432 U a x s=
      stepUnit (actualFramePhysicalField432 U a) x s:=by
  cases s with
  | inl j=>rfl
  | inr j=>simp [actualFrameStepGroup432,stepUnit,actualFramePhysicalField432,
      actualFrameExpGroupNeg432,mul_inv_rev]

theorem actualFramePathGroupPhysical432(U:Config n)(a:ActualFrameInput n)
    (x:Site n)(p:List Step):actualFramePathGroup432 U a x p=
      signedTransport (actualFramePhysicalField432 U a) x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [actualFramePathGroup432,signedTransport,
      actualFrameStepGroupPhysical432,ih]

theorem actualSignedTransportReverse432(V:Config n)(x:Site n)(p:List Step):
    signedTransport V (endSigned x p) (reverseGaugeRoute p)=
      (signedTransport V x p)⁻¹:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,reverseGaugeRoute]
  | cons s p ih=>
    simp only [endSigned,reverseGaugeRoute,signedTransport_append,ih,actualGaugeReverseEnd,
      signedTransport,mul_one,mul_inv_rev]
    have h:=cancel_unit V x s
    have hs:stepUnit V (stepEnd x s) (reverseStep s)=(stepUnit V x s)⁻¹:=by
      calc
        _=(stepUnit V x s)⁻¹*(stepUnit V x s*stepUnit V (stepEnd x s) (reverseStep s)):=by group
        _=_:=by rw [h,mul_one]
    rw [hs]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Raw native compact pair in exact literal actual ordered frame
table, with same actual root/paths and same physical selected input. -/
def actualOriginalFramePair432(V:Config n)(root:Site n)(lift:I→LiftVector)
    (σ:FrameOrder)(x u:I)(π:FrameOrder):SU2:=
  signedTransport V root (actualOrderedLiftRoute σ (lift x))*
  signedTransport V (endSigned root (canonicalRoute (lift x)))
    (actualOrderedLiftRoute π (lift u-lift x))*
  (signedTransport V root (actualOrderedLiftRoute σ (lift u)))⁻¹

def actualFrameCorrectionGroup432(z:FrameVec I)(x:I):SU2:=
  actualFrameExpGroup (fun c=>z (x,c))

theorem actualOriginalFrameObjectiveGroup432 (U:Config n)(a:ActualFrameInput n)
    (root:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I):
    actualFrameObjective U (actualOrderedFrameTable root lift σ) a z=
      totalCost (actualOriginalFramePair432 (actualFramePhysicalField432 U a) root lift σ)
        (fun _ : FrameOrder=>1/24) (actualFrameCorrectionGroup432 z)/
          (2*(Fintype.card I:ℝ)^2):=by
  apply actualFrameObjectiveGroupExact
  · intro x;exact (actualFrameExpGroupMatrix _).symm
  · intro u;rw [←actualFrameExpGroupNeg432];exact (actualFrameExpGroupMatrix _).symm
  · intro x u o
    simp only [actualFramePairMatrix,actualOrderedFrameTable,
      ←actualFramePathGroupRead432,actualFramePathGroupPhysical432,
      actualOriginalFramePair432,actualSignedTransportReverse432,fund_mul,fund_inv]

/-- Positive complete pair sum: one actual term is bounded by
the literal trial sum. Uniform 1/24 gives exact sqrt(24)*p0. -/
theorem actualOriginalFrameTrialPairCap432(V:Config n)(root:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(h:I→SU2)(d:ℝ)(hd:0≤d)
    (hRaw:∀x u o,chord (actualOriginalFramePair432 V root lift σ x u o)≤d)
    (hMin:totalCost (actualOriginalFramePair432 V root lift σ)
      (fun _ : FrameOrder=>1/24) h≤
      totalCost (actualOriginalFramePair432 V root lift σ)
        (fun _ : FrameOrder=>1/24) (fun _=>1))
    (x u:I)(o:FrameOrder):
    chord (h x*actualOriginalFramePair432 V root lift σ x u o*(h u)⁻¹)≤
      Real.sqrt 24*(Fintype.card I:ℝ)*d:=by
  let W:=actualOriginalFramePair432 V root lift σ
  let w:FrameOrder→ℝ:=fun _=>1/24
  have hcost:totalCost W w (fun _=>1)≤(Fintype.card I:ℝ)^2*d²:=by
    unfold totalCost pairCost
    have ho:∀x u:I,(∑o:FrameOrder,w o*chord ((1:SU2)*W x u o*(1:SU2)⁻¹)^2)≤d²:=by
      intro x u
      calc
        _≤∑_o:FrameOrder,(1/24:ℝ)*d²:=by
          apply Finset.sum_le_sum
          intro o _
          simp only [one_mul,inv_one,mul_one,w]
          exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (Real.sqrt_nonneg _) hd).2 (hRaw x u o)) (by norm_num)
        _=d²:=by simp [FrameOrder,Fintype.card_perm];ring
    calc
      _≤∑_x:I,∑_u:I,d²:=by
        apply Finset.sum_le_sum
        intro x _
        exact Finset.sum_le_sum (fun u _=>ho x u)
      _=_:=by simp;ring
  have hp:(1/24:ℝ)*chord (h x*W x u o*(h u)⁻¹)^2≤totalCost W w h:=by
    unfold totalCost pairCost
    have h0:∀i j: I,∀o':FrameOrder,0≤w o'*chord (h i*W i j o'*(h j)⁻¹)^2:=by intros; positivity
    apply (Finset.single_le_sum (fun o' _=>h0 x u o') (Finset.mem_univ o)).trans
    apply (Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun o' _=>h0 x j o')) (Finset.mem_univ u)).trans
    exact Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun o' _=>h0 i j o'))) (Finset.mem_univ x)
  have hfinal:=hp.trans (hMin.trans hcost)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  -- actual goal ordered nonnegative square comparison
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤24)]
  nlinarith only [hfinal]

/-- Root-relative correction in actual physical sample. -/
theorem actualOriginalFrameRootCorrectionCap432(V:Config n)(root:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(h:I→SU2)(d:ℝ)(hd:0≤d)
    (hRaw:∀x u o,chord (actualOriginalFramePair432 V root lift σ x u o)≤d)
    (hMin:totalCost (actualOriginalFramePair432 V root lift σ)
      (fun _ : FrameOrder=>1/24) h≤
      totalCost (actualOriginalFramePair432 V root lift σ)
        (fun _ : FrameOrder=>1/24) (fun _=>1))
    (r0 x:I):
    chord ((h r0)⁻¹*h x)≤(Real.sqrt 24*(Fintype.card I:ℝ)+1)*d:=by
  let W:=actualOriginalFramePair432 V root lift σ x r0 1
  have hp:=actualOriginalFrameTrialPairCap432 V root lift σ h d hd hRaw hMin x r0 1
  have he:(h r0)⁻¹*h x=(h r0)⁻¹*(h x*W*(h r0)⁻¹)*(h r0)*W⁻¹:=by group
  rw [he]
  have hc:=nativeChordMul ((h r0)⁻¹*(h x*W*(h r0)⁻¹)*(h r0)) W⁻¹
  rw [show (h r0)⁻¹*(h x*W*(h r0)⁻¹)*(h r0)=
    (h r0)⁻¹*(h x*W*(h r0)⁻¹)*((h r0)⁻¹)⁻¹ from by rw [inv_inv],
    chordConj,chordInv] at hc
  exact hc.trans (by linarith [hRaw x r0 1])

theorem actualFrameExpGroupZero432:actualFrameExpGroup (0:Fin 3→ℝ)=1:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup (0:Fin 3→ℝ))=1
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat]
  have hc:actualFrameCosSeries 0=1:=by
    unfold actualFrameCosSeries
    rw [tsum_eq_single 0]
    · norm_num
    · intro j hj;simp [zero_pow hj]
  simp [hc,quat]

/-- Actual selected protected minimizer no worse than the true axial
trial z=0 suffices. This uses the exact current exp-coordinate objective,
not an independent compact-group minimizer or separate refit. -/
theorem actualOriginalFrameRootCorrectionFromProtectedMin432
    (U:Config n)(a:ActualFrameInput n)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (z:FrameVec I)(d:ℝ)(hd:0≤d)
    (hRaw:∀x u o,chord (actualOriginalFramePair432
      (actualFramePhysicalField432 U a) root lift σ x u o)≤d)
    (hMin:actualFrameObjective U (actualOrderedFrameTable root lift σ) a z≤
      actualFrameObjective U (actualOrderedFrameTable root lift σ) a 0)
    (r0 x:I):
    chord ((actualFrameCorrectionGroup432 z r0)⁻¹*
      actualFrameCorrectionGroup432 z x)≤(Real.sqrt 24*(Fintype.card I:ℝ)+1)*d:=by
  rw [actualOriginalFrameObjectiveGroup432,actualOriginalFrameObjectiveGroup432] at hMin
  have hh:actualFrameCorrectionGroup432 (0:FrameVec I)=(fun _=>1):=by
    funext y
    unfold actualFrameCorrectionGroup432
    exact actualFrameExpGroupZero432
  rw [hh] at hMin
  have hp:0<(2*(Fintype.card I:ℝ)^2):=by positivity
  exact actualOriginalFrameRootCorrectionCap432 (actualFramePhysicalField432 U a)
    root lift σ (actualFrameCorrectionGroup432 z) d hd hRaw
    ((div_le_div_right hp).mp hMin) r0 x

end Step17Source.Occupied.HardTwo
