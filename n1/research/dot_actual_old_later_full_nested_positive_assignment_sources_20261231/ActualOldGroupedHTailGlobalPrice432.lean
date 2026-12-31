import ActualOldGroupedTCutPrice432
import XuGap.ActualU1WilsonFrameU01
import Mathlib.Analysis.SpecificLimits.Normed

/-! Actual original universal unstruck H and finite tail prices.
These use the true signed AP shift unitary for EVERY real U,
including offcap. No admitted spectral sign bound is needed
for H or the bounded remainder r<k. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
  XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1MatrixSpectralU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldWilsonH_globalNorm432 (U:Config n):‖wilsonH U‖≤13:=by
  let W:=actualWilsonFrame U
  have hChir:‖W.chir‖=1:=unitary_norm _ (by rw [W.chirSA,W.chirSq])
  have hDiff:∀i,‖W.diff i‖≤1:=by
    intro i
    unfold WilsonFrame.diff
    rw [norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
    linarith [norm_sub_le (W.T i) (star (W.T i)),W.shift_norm i,norm_star (W.T i)]
  have hInc:∀i,‖W.inc i‖≤3:=by
    intro i
    unfold WilsonFrame.inc
    refine (norm_add_le _ _).trans ?_
    have h:=norm_mul_le (W.gamma i) (W.diff i)
    rw [W.gamma_norm,one_mul] at h
    linarith [W.lap_norm i,hDiff i]
  have hH0:‖W.H0‖≤13:=by
    unfold WilsonFrame.H0
    have h:= (norm_sum_le Finset.univ W.inc).trans
      (Finset.sum_le_sum fun i _=>hInc i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    linarith [norm_add_le (-(1:Op n)) (∑i,W.inc i)]
  rw [←actual_H_literal U]
  unfold WilsonFrame.H
  have h:=norm_mul_le W.chir W.H0
  rw [hChir,one_mul] at h
  exact h.trans hH0

theorem actualOldSlack_globalNorm432(U:Config n):‖slack (wilsonH U)‖≤2:=by
  unfold slack
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_smul,show ‖(1/256:ℂ)‖=1/256 by norm_num]
  have h:‖wilsonH U^2‖≤13^2:= (norm_pow_le _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (actualOldWilsonH_globalNorm432 U) _)
  linarith

/-- Restrict actual full physical finite spin/color matrix to
one entry: application to an actual Euclidean unit coordinate.
This uses the same signed AP site basis, not an operator norm
of a different local matrix. -/
theorem actualOldNativeMatrixEntryNorm432(A:Op n)(i j:Slot n):‖A i j‖≤‖A‖:=by
  classical
  let v:=EuclideanSpace.basisFun (Slot n) ℂ j
  have hv:‖v‖=1:=(EuclideanSpace.basisFun (Slot n) ℂ).orthonormal.norm_eq_one j
  have hA:=Matrix.l2_opNorm_mulVec A v
  have he:‖A i j‖≤‖(EuclideanSpace.equiv (Slot n) ℂ).symm (A *ᵥ (WithLp.equiv 2 _ v))‖:=by
    simpa [v,Matrix.mulVec,EuclideanSpace.basisFun_apply] using
      (PiLp.norm_apply_le_norm ((EuclideanSpace.equiv (Slot n) ℂ).symm
        (A *ᵥ (WithLp.equiv 2 _ v))) i)
  exact he.trans (by simpa [hv] using hA)

/-- Actual whole 12×12 block restricted from native full
physical matrix. A conservative factor 12 is used ONLY for
H and the finite tail, not the geometric capped T^k block. -/
theorem actualOldNativeSiteBlockNorm432(A:Op n)(x y:Site n):
    ‖actualOldSiteBlock A x y‖≤12*‖A‖:=by
  have hHS:actualOldBlockHSsq (actualOldSiteBlock A x y)≤
      (12*‖A‖)^2:=by
    unfold actualOldBlockHSsq actualOldSiteBlock
    calc
      _≤∑i:OldFermionFiber,∑j:OldFermionFiber,‖A‖^2:=
        Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>
          pow_le_pow_left₀ (norm_nonneg _) (actualOldNativeMatrixEntryNorm432 A (x,i) (y,j)) _
      _=_:=by simp [OldFermionFiber] <;> ring
  refine (actualOldColorSpinBlock_opNorm_le_HS432 _).trans
    ((Real.sqrt_le_sqrt hHS).trans_eq ?_)
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)]

def actualOldHBlockPrice432(x y:Site n):ℝ:=actualOldRawGroupedBallPrice432 1 156 x y

def actualOldTailBlockPrice432(r:ℕ)(x y:Site n):ℝ:=
  actualOldRawGroupedBallPrice432 (2*r) (12*2^r) x y

theorem actualOldHBlockPrice_bound432(U:Config n)(x y:Site n):
    ‖actualOldSiteBlock (wilsonH U) x y‖≤actualOldHBlockPrice432 x y:=by
  classical
  by_cases h:y∈actualOldRawBall432 x 1
  · simp only [actualOldHBlockPrice432,actualOldRawGroupedBallPrice432,if_pos h]
    exact (actualOldNativeSiteBlockNorm432 _ _ _).trans
      (by linarith [actualOldWilsonH_globalNorm432 U])
  · rw [(actualOldWilsonHRange432 (n:=n)).zero U x y (by simpa [actualOldRawBall432] using h)]
    simp [actualOldHBlockPrice432,actualOldRawGroupedBallPrice432,h]

theorem actualOldTailBlockPrice_bound432(r:ℕ)(U:Config n)(x y:Site n):
    ‖actualOldSiteBlock ((slack (wilsonH U))^r) x y‖≤actualOldTailBlockPrice432 r x y:=by
  classical
  by_cases h:y∈actualOldRawBall432 x (2*r)
  · simp only [actualOldTailBlockPrice432,actualOldRawGroupedBallPrice432,if_pos h]
    exact (actualOldNativeSiteBlockNorm432 _ _ _).trans
      (mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (actualOldSlack_globalNorm432 U) _)) (by positivity))
  · have hRange:ActualOldBlockRange432 (fun V=>(slack (wilsonH V))^r) (2*r):=by
      simpa [Nat.mul_comm] using (actualOldSlackRange432 (n:=n)).pow r
    rw [hRange.zero U x y (by simpa [actualOldRawBall432] using h)]
    simp [actualOldTailBlockPrice432,actualOldRawGroupedBallPrice432,h]

theorem actualOldHBlockPrice_row432(x:Site n):
    (∑y,actualOldHBlockPrice432 x y)≤3^4*156:=
  actualOldRawGroupedBallPrice_row432 1 156 (by norm_num) x

theorem actualOldTailBlockPrice_row432(r:ℕ)(x:Site n):
    (∑y,actualOldTailBlockPrice432 r x y)≤(4*r+1:ℝ)^4*(12*2^r):=by
  have h:=actualOldRawGroupedBallPrice_row432 (2*r) (12*2^r) (by positivity) x
  convert h using 1 <;> push_cast <;> ring

end
end XuGap.ActualMicroscopicRowsU01
