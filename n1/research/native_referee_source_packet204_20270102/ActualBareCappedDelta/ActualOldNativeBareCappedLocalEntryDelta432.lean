import ActualOldNativeBareProfileGlobalLipschitz432
import ActualOldNativeBareCutHullLocalRecovered432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]
theorem actualOldNativeBareSiteBlockHSsqDelta432(A B:Op n)(x y:Site n)(D δ:ℝ)
    (hD:0≤D)(hδ:0≤δ)
    (hA:∀i j:ActualOldNativeBareFiber432,‖A (x,i.1,i.2) (y,j.1,j.2)‖≤D)
    (hB:∀i j:ActualOldNativeBareFiber432,‖B (x,i.1,i.2) (y,j.1,j.2)‖≤D)
    (hAB:∀i j:ActualOldNativeBareFiber432,‖A (x,i.1,i.2) (y,j.1,j.2)-B (x,i.1,i.2) (y,j.1,j.2)‖≤δ):
    |actualOldNativeBareSiteBlockHSsq432 A x y-actualOldNativeBareSiteBlockHSsq432 B x y|≤288*D*δ:=by
  unfold actualOldNativeBareSiteBlockHSsq432
  simp_rw [←Finset.sum_sub_distrib]
  calc
    _≤∑i:ActualOldNativeBareFiber432,|(∑j:ActualOldNativeBareFiber432,
      (‖A (x,i.1,i.2) (y,j.1,j.2)‖^2-‖B (x,i.1,i.2) (y,j.1,j.2)‖^2))| :=Finset.abs_sum_le_sum_abs _ _
    _≤∑i:ActualOldNativeBareFiber432,∑j:ActualOldNativeBareFiber432,2*D*δ:=by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      let a:=A (x,i.1,i.2) (y,j.1,j.2)
      let b:=B (x,i.1,i.2) (y,j.1,j.2)
      have hd:|‖a‖-‖b‖|≤δ:=(abs_norm_sub_norm_le a b).trans (hAB i j)
      have hsum:0≤‖a‖+‖b‖:=by positivity
      have hsum2:‖a‖+‖b‖≤2*D:=by linarith [hA i j,hB i j]
      rw [show ‖a‖^2-‖b‖^2=(‖a‖-‖b‖)*(‖a‖+‖b‖) by ring,abs_mul,abs_of_nonneg hsum]
      simpa only [mul_comm δ (2*D)] using mul_le_mul hd hsum2 hsum hδ
    _=288*D*δ:=by simp [ActualOldNativeBareFiber432]; ring

theorem actualOldNativeBareCappedLocalEntryDelta432:
    ∃M:ℝ,0≤M ∧ ∀ (k:ℕ)(A B:Op n)(x y:Site n)(D δ:ℝ),
    0≤D→0≤δ→
    (∀i j:ActualOldNativeBareFiber432,‖A (x,i.1,i.2) (y,j.1,j.2)‖≤D)→
    (∀i j:ActualOldNativeBareFiber432,‖B (x,i.1,i.2) (y,j.1,j.2)‖≤D)→
    (∀i j:ActualOldNativeBareFiber432,‖A (x,i.1,i.2) (y,j.1,j.2)-B (x,i.1,i.2) (y,j.1,j.2)‖≤δ)→
    ∀i j:ActualOldNativeBareFiber432,
    ‖actualOldNativeBareCappedBlocks432 k A (x,i.1,i.2) (y,j.1,j.2)-
      actualOldNativeBareCappedBlocks432 k B (x,i.1,i.2) (y,j.1,j.2)‖≤
      (1+M*288*D^2/actualOldNativeBareBlockScale432 k)*δ :=by
  obtain ⟨M,hM,hLip⟩:=actualOldNativeBareProfileGlobalLipschitz432
  refine ⟨M,hM,?_⟩
  intro k A B x y D δ hD hδ hA hB hAB i j
  let S:=actualOldNativeBareBlockScale432 k
  have hS:0<S:=by unfold S actualOldNativeBareBlockScale432 actualOldNativeBareBlockRho432;positivity
  let u:=actualOldNativeBareSiteBlockHSsq432 A x y/S
  let v:=actualOldNativeBareSiteBlockHSsq432 B x y/S
  let a:=A (x,i.1,i.2) (y,j.1,j.2)
  let b:=B (x,i.1,i.2) (y,j.1,j.2)
  let f:=actualOldNativeBareBlockProfile432
  have hf:0≤f u:=Real.smoothTransition.nonneg _
  have hf1:f u≤1:=Real.smoothTransition.le_one _
  have hp:|u-v|≤288*D*δ/S:=by
    dsimp [u,v]
    rw [←sub_div,abs_div,abs_of_pos hS]
    exact div_le_div_of_nonneg_right (actualOldNativeBareSiteBlockHSsqDelta432 A B x y D δ hD hδ hA hB hAB) hS.le
  change ‖(f u:ℂ)*a-(f v:ℂ)*b‖≤_
  rw [show (f u:ℂ)*a-(f v:ℂ)*b=(f u:ℂ)*(a-b)+((f u:ℂ)-(f v:ℂ))*b by ring]
  calc
    _≤‖(f u:ℂ)*(a-b)‖+‖((f u:ℂ)-(f v:ℂ))*b‖:=norm_add_le _ _
    _≤1*δ+(M*(288*D*δ/S))*D:=by
      rw [norm_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hf]
      exact add_le_add
        (mul_le_mul hf1 (hAB i j) (norm_nonneg _) (by norm_num))
        (mul_le_mul ((hLip u v).trans (mul_le_mul_of_nonneg_left hp hM)) (hB i j) (norm_nonneg _) (by positivity))
    _=(1+M*288*D^2/S)*δ:=by ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCappedLocalEntryDelta432
