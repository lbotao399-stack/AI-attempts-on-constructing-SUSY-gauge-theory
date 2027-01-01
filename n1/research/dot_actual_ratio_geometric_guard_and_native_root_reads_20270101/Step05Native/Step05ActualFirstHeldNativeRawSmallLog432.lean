import Step05ActualOldSmallLogExactCore432
import ActualChronologicalPhysicalHeldChart432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Exact inverse on the original physical i-Pauli small chart.
The exponential and the log are the existing physical definitions,
not new coordinate maps. The final lemma pays the raw-log identity
for the genuine actualHeldNativeField and actualHeldCompletion.
The first wrapper A.rawNative must still be bound to this same
constructor at its actual cut, not silently replaced. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix

theorem actualFirstFrameExpSkewColor432 (v:Fin 3→ℝ)(c:Fin 3):
    actualOldSkewColorVector432 (actualFrameExpGroup v) c=
      actualFrameSincSeries (∑d,v d^2)*v c:=by
  unfold actualOldSkewColorVector432
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat]
  rcases colorCoeff_formula (quat (actualFrameCosSeries (∑d,v d^2))
      (actualFrameSincSeries (∑d,v d^2)*v 2)
      (actualFrameSincSeries (∑d,v d^2)*v 1)
      (actualFrameSincSeries (∑d,v d^2)*v 0)) with ⟨h0,h1,h2⟩
  fin_cases c
  · change colorCoeff _ (0:Fin 3)=actualFrameSincSeries (∑d,v d^2)*v 0
    rw [h0]; simp [quat,Complex.add_im,Complex.mul_im] <;> ring
  · change colorCoeff _ (1:Fin 3)=actualFrameSincSeries (∑d,v d^2)*v 1
    rw [h1]; simp [quat,Complex.add_re,Complex.mul_re] <;> ring
  · change colorCoeff _ (2:Fin 3)=actualFrameSincSeries (∑d,v d^2)*v 2
    rw [h2]; simp [quat,Complex.add_im,Complex.mul_im] <;> ring

theorem actualFirstFrameExpSmallLogInverse432(v:Fin 3→ℝ)(c:Fin 3)
    (hsmall:Real.sqrt (∑d,v d^2)<Real.pi/2):
    actualOldSmallLog432 (actualFrameExpGroup v) c=v c:=by
  let s:ℝ:=∑d,v d^2
  let r:ℝ:=Real.sqrt s
  have hs:0≤s:=Finset.sum_nonneg fun d _=>sq_nonneg (v d)
  have hr0:0≤r:=Real.sqrt_nonneg _
  have hr2:r^2=s:=Real.sq_sqrt hs
  have hsr:r<Real.pi/2:=hsmall
  by_cases hz:r=0
  · have hsum: v 0^2+v 1^2+v 2^2=0:=by
      simpa [s,Fin.sum_univ_three,hz] using hr2.symm
    have hzero:∀d:Fin 3,v d=0:=by
      intro d
      have h0:v 0=0:=by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]
      have h1:v 1=0:=by nlinarith [sq_nonneg (v 0),sq_nonneg (v 2)]
      have h2:v 2=0:=by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
      fin_cases d
      · exact h0
      · exact h1
      · exact h2
    simp [actualOldSmallLog432,actualOldSkewRadius432,
      actualFirstFrameExpSkewColor432,hzero]
  · have hp:0<r:=lt_of_le_of_ne hr0 (Ne.symm hz)
    have hsin:0<Real.sin r:=Real.sin_pos_of_pos_of_lt_pi hp
      (by linarith [Real.pi_pos])
    have hsk:∀d:Fin 3,actualOldSkewColorVector432 (actualFrameExpGroup v) d=
        (Real.sin r/r)*v d:=by
      intro d
      rw [actualFirstFrameExpSkewColor432,←show r^2=(∑d,v d^2) from hr2,
        actualFrameSincSquareEval r hz]
    have hR:actualOldSkewRadius432 (actualFrameExpGroup v)=Real.sin r:=by
      unfold actualOldSkewRadius432
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hsin.le).mp
      rw [Real.sq_sqrt (Finset.sum_nonneg fun d _=>sq_nonneg _)]
      simp only [hsk,mul_pow,←Finset.mul_sum]
      rw [←show r^2=(∑d,v d^2) from hr2]
      field_simp
    have hinv:Real.arcsin (Real.sin r)=r:=
      Real.arcsin_sin (by linarith [Real.pi_pos]) hsr.le
    unfold actualOldSmallLog432
    simp only [hR,hsin.ne',if_false,hinv,hsk]
    field_simp

variable {n:ℕ}[NeZero n]{I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) RR)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)(used:Finset I)
    (z:used→ℝ)(unused:I→ℝ)

theorem actualFirstHeldNativeRawSmallLog432(i:used)
    (hfree:frozen (w.loc i.val).1=false)
    (hsmall:Real.sqrt (∑d:Fin 3,
      (actualHeldCoordinate w A g (actualHeldCompletion used z unused)
        ((w.loc i.val).1,d))^2)<Real.pi/2):
    actualOldSmallLog432
      (actualHeldNativeField w A g Ubar UF frozen
        (actualHeldCompletion used z unused) (w.loc i.val).1*
        (Ubar (w.loc i.val).1)⁻¹) (w.loc i.val).2=
      w.mean A i.val+g*z i:=by
  rw [actualHeldNativeField,if_neg (by simp [hfree]),mul_inv_cancel_right]
  rw [actualFirstFrameExpSmallLogInverse432 _ _ hsmall]
  change actualHeldCoordinate w A g (actualHeldCompletion used z unused)
    (w.loc i.val)=_
  rw [actualHeldCoordinate_at]
  simp [actualHeldCompletion,i.property]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHeldNativeRawSmallLog432

