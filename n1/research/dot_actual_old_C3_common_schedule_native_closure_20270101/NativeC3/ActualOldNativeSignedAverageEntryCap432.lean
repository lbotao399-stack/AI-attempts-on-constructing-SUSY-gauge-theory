import ActualOldNativeFstarSignedComplexBox432
import ActualOldNativeRealSymComplexBox432
import ActualHistoryExteriorSignedSharp432
import ActualOldNativeFstarUniformDoubleLiftCap432

/-! True finite C3 projection cap: real and sharp half-averages
do not increase uniform entry price. Actual signed monomial
conjugation has exactly one source/target phase, and all 384
weights total one. The three-form gamma term is separate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldNativeFacePhaseCap432(σ:HistSignedCoord)(p:HistMomentum)
    (I:Finset (Fin 4))(w:ℝ)(hw:0≤w)(hp:p∈actualHistoryComplexBox432 w):
    ‖histFaceSignedPhase σ p I‖≤Real.exp ((I.card:ℝ)*w):=by
  unfold histFaceSignedPhase
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_prod]
  have hsign:∀i,‖histAxisSign σ i‖=1:=by intro i;unfold histAxisSign;split <;> simp
  simp_rw [hsign]
  simp only [Finset.prod_const_one,one_mul,Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have he:(-Complex.I*(∑i∈I,if σ.2 i then p i else 0)).re=
    ∑i∈I,if σ.2 i then (p i).im else 0:=by
    simp only [Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.I_re,Complex.I_im,neg_zero,
      zero_mul,neg_mul,one_mul,zero_sub,sub_neg_eq_add,zero_add,Complex.im_sum,neg_neg]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  rw [he]
  calc
    _≤∑i∈I,w:=by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (le_abs_self _).trans (hp i).2.le
      · exact hw
    _=_:=by simp [nsmul_eq_mul]

theorem actualOldNativeSignedConjugationEntryCap432(r:ℕ)(σ:HistSignedCoord)(p:HistMomentum)
    (X:Matrix (HistFace r) (HistFace r) ℂ)(w M:ℝ)(hw:0≤w)(hM:0≤M)
    (hp:p∈actualHistoryComplexBox432 w)(hX:∀i j,‖X i j‖≤M)(a b:HistFace r):
    ‖((histCohomologicalAction r σ p)⁻¹*X*histCohomologicalAction r σ p) a b‖≤
      Real.exp (2*(r:ℝ)*w)*M:=by
  have hpNeg:(-p)∈actualHistoryComplexBox432 w:=by intro i;simpa using hp i
  let e:=actualHistFaceImage432 r σ.1
  rw [actualHistCohomologicalInverse432]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,actualHistCohomologicalActionEntry432]
  rw [Finset.sum_eq_single (e b)]
  · rw [Finset.sum_eq_single (e a)]
    · simp only [e,if_true,if_pos rfl]
      rw [norm_mul,norm_mul]
      have h1:=actualOldNativeFacePhaseCap432 σ (-p) a.val w hw hpNeg
      have h2:=actualOldNativeFacePhaseCap432 σ p b.val w hw hp
      rw [a.property] at h1
      rw [b.property] at h2
      exact (mul_le_mul (mul_le_mul h1 (hX (e a) (e b)) (norm_nonneg _) (Real.exp_pos _).le)
        h2 (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_comm (Real.exp ((r:ℝ)*w)*M),mul_assoc,←mul_assoc,←Real.exp_add];ring_nf)
    · intro i _ hi
      simp [e,hi]
    · simp
  · intro j _ hj
    simp [e,hj]
  · simp

theorem actualOldNativeSignedAverageEntryCap432(r:ℕ)(B:HistMomentum→Matrix (HistFace r) (HistFace r) ℂ)
    (w M:ℝ)(hw:0≤w)(hM:0≤M)
    (hB:∀p∈actualHistoryComplexBox432 w,∀i j,‖B p i j‖≤M)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(a b:HistFace r):
    ‖histSignedSymmetricAverage r B p a b‖≤Real.exp (2*(r:ℝ)*w)*M:=by
  unfold histSignedSymmetricAverage
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
  simp only [Matrix.sum_apply]
  have h384:Fintype.card HistSignedCoord=384:=by
    simp [HistSignedCoord,Fintype.card_perm,Fintype.card_fun]
    decide
  calc
    _≤‖(1/384:ℂ)‖*∑σ:HistSignedCoord,
      ‖((histCohomologicalAction r σ p)⁻¹*B (histSignedMomentum σ p)*histCohomologicalAction r σ p) a b‖:=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _≤‖(1/384:ℂ)‖*∑σ:HistSignedCoord,Real.exp (2*(r:ℝ)*w)*M:=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _=>actualOldNativeSignedConjugationEntryCap432 r σ p
        _ w M hw hM hp (hB _ (actualOldNativeSignedMomentumBox432 σ w p hp)) a b) (norm_nonneg _)
    _=_:=by simp [h384,norm_div,norm_natCast,Complex.norm_natCast] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeSignedAverageEntryCap432
