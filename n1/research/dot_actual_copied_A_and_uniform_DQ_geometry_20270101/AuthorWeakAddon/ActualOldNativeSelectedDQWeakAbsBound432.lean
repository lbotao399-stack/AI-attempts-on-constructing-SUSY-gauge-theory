import ActualOldNativeSameBorelSelectedDQWeak432
import ActualOldNativeRootedLinearGlobalBound432

/-! Actual weak DQ coefficients have a deterministic before-period
absolute bound, with scalar per-color cap obtained from the exact
three-color adjoint isometry and original rotated single column. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualOldNativeRotatedColumnColorAbs432(g:Site N.val→SU2)(q:ActualOldDirectCol432 N)(e:Link N.val)(c:Fin 3):
    |actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (e,c)|≤1:=by
  let z:=fun c:Fin 3=>actualOldDirectFrameInput432 N q (e,c)
  let w:=actualOldRootColorRotate432 (g e.1) z
  change |w c|≤1
  have hz:∑d:Fin 3,(z d)^2≤1:=by
    by_cases he:e=q.1
    · subst e
      have hh:∀d:Fin 3,z d=(if d=q.2 then 1 else 0):=by
        intro d
        by_cases hd:d=q.2
        · subst d;simp [z,actualOldDirectFrameInput432]
        · have hd':(q.1,d)≠q:=fun h=>hd (congrArg Prod.snd h)
          simp [z,actualOldDirectFrameInput432,hd,hd']
      simp_rw [hh,ite_pow,one_pow,zero_pow (by decide:2≠0)]
      simp
    · have hh:∀d:Fin 3,z d=0:=by
        intro d
        have hd':(e,d)≠q:=fun h=>he (congrArg Prod.fst h)
        simp [z,actualOldDirectFrameInput432,hd']
      simp [hh]
  have hsq:(w c)^2≤1:=calc
    _≤∑d:Fin 3,(w d)^2:=Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ c)
    _=∑d:Fin 3,(z d)^2:=actualOldAdjColorNorm432 _ _
    _≤_:=hz
  rw [←sq_abs] at hsq
  nlinarith [abs_nonneg (w c)]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualOldNativeSelectedDQWeakAbsBound432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (U:Config N.val)(g:Site N.val→SU2)(q:ActualOldDirectCol432 N)(c:Fin 3)(K:ℕ)(hLK:L≤K)
    (hPair:∀i j o,(actualOrderedLiftRoute o (D.lift j-D.lift i)).length≤K)
    (ε:ℝ)(hε:0≤ε)
    (hGauge:actualOldDirectReferenceDQValue432 N U D c q=
      ∑d:Fin 3,adjColor ((g D.rootL)⁻¹) c d*
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
          (actualOldProtectedRecordGauge432 N g D)
          (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) d)
    (hWeak:∑d:Fin 3,(
      actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
        (actualOldProtectedRecordGauge432 N g D)
        (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) d-
      actualFirstRecordRootedBondLinear432 D
        (fun e=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (e,d)))^2≤ε^2):
    |actualOldDirectReferenceDQValue432 N U D c q|≤3*(5*(K:ℝ)+ε):=by
  let flat:=fun d:Fin 3=>actualFirstRecordRootedBondLinear432 D
    (fun e=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (e,d))
  let phys:=fun d:Fin 3=>actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
      (actualOldProtectedRecordGauge432 N g D)
      (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) d
  have hflat:∀d,|flat d|≤5*(K:ℝ):=by
    intro d
    have h:=actualOldNativeRootedRecordGlobalBound432 (N:=N) hL D
      (fun e=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (e,d)) 1 (by norm_num)
      (fun e=>actualOldNativeRotatedColumnColorAbs432 N g q e d) K hLK hPair hPair
    simpa [flat] using h
  have hphys:∀d,|phys d|≤5*(K:ℝ)+ε:=by
    intro d
    have hsq:(phys d-flat d)^2≤ε^2:=
      (Finset.single_le_sum (fun k (_:k∈Finset.univ)=>sq_nonneg (phys k-flat k)) (Finset.mem_univ d)).trans hWeak
    have hh:|phys d-flat d|≤ε:=by rw [←sq_abs] at hsq;nlinarith [abs_nonneg (phys d-flat d)]
    calc
      |phys d|=|(phys d-flat d)+flat d|:=by ring_nf
      _≤|phys d-flat d|+|flat d|:=abs_add_le _ _
      _≤_:=by linarith [hflat d]
  let u:SU2:=(g D.rootL)⁻¹
  have hrot:∀d:Fin 3,|adjColor u c d|≤1:=by
    intro d
    let z:Fin 3→ℝ:=Pi.single d 1
    have hz:∑k:Fin 3,(z k)^2=1:=by simp [z,Pi.single_apply,ite_pow]
    have hh:∀i:Fin 3,∑k:Fin 3,adjColor u i k*z k=adjColor u i d:=by
      intro i; classical
      rw [Finset.sum_eq_single d]
      · simp [z]
      · intro k _ hk;simp [z,Pi.single_apply,hk]
      · simp
    have hsum:=actualOldAdjColorNorm432 u z
    change (∑i:Fin 3,(∑k:Fin 3,adjColor u i k*z k)^2)=(∑k:Fin 3,(z k)^2) at hsum
    simp_rw [hh,hz] at hsum
    have hs:(adjColor u c d)^2≤1:=(Finset.single_le_sum (fun k (_:k∈Finset.univ)=>sq_nonneg (adjColor u k d)) (Finset.mem_univ c)).trans_eq hsum
    rw [←sq_abs] at hs
    nlinarith [abs_nonneg (adjColor u c d)]
  rw [hGauge]
  change |∑d:Fin 3,adjColor u c d*phys d|≤_
  calc
    _≤∑d:Fin 3,|adjColor u c d*phys d|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑d:Fin 3,(5*(K:ℝ)+ε):=by
      apply Finset.sum_le_sum
      intro d _
      rw [abs_mul]
      simpa using mul_le_mul (hrot d) (hphys d) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    _=_:=by simp <;> ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRotatedColumnColorAbs432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedDQWeakAbsBound432
