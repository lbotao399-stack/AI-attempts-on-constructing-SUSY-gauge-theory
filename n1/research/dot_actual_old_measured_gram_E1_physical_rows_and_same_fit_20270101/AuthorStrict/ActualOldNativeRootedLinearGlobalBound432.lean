import ActualOldNativeRootedLinearMap432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
theorem actualOldNativeSignedLinearBound432(A:Cochain N.val)(d:ℝ)(hd:0≤d)
    (h:∀e,|A e|≤d)(x:Site N.val)(p:List Step):
    |sumSigned A x p|≤(p.length:ℝ)*d:=by
  induction p generalizing x with
  | nil=>simp [sumSigned]
  | cons s p ih=>
    have hs:|stepVal A x s|≤d:=by cases s <;> simp [stepVal,h]
    rw [sumSigned]
    exact (abs_add_le _ _).trans (by simp;linarith [ih (stepEnd x s)])
theorem actualOldNativeFrameResponseBound432{S O:Type}[Fintype S][Nonempty S][Fintype O]
    (site:S→Site N.val)(path:S→S→O→List Step)(w:O→ℝ)(hw:∀o,0≤w o)(hwu:∑o,w o=1)
    (A:Cochain N.val)(δ:ℝ)(hδ:0≤δ)(hA:∀e,|A e|≤δ)(K:ℕ)
    (hK:∀x y o,(path x y o).length≤K)(x:S):
    |frameResponse site path w A x|≤(K:ℝ)*δ:=by
  unfold frameResponse
  rw [abs_div,abs_neg,abs_of_nonneg (by positivity:(0:ℝ)≤Fintype.card S)]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=S))).mpr
  calc
    _≤∑y:S,|∑o:O,w o*sumSigned A (site x) (path x y o)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑y:S,∑o:O,w o*((K:ℝ)*δ):=by
      apply Finset.sum_le_sum
      intro y _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro o _
      rw [abs_mul,abs_of_nonneg (hw o)]
      apply mul_le_mul_of_nonneg_left _ (hw o)
      exact (actualOldNativeSignedLinearBound432 A δ hδ hA (site x) (path x y o)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hK x y o) hδ)
    _=(K:ℝ)*δ*Fintype.card S:=by
      simp [←Finset.sum_mul,hwu,nsmul_eq_mul]
      ring
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualOldNativeRootedRecordGlobalBound432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:Cochain N.val)(δ:ℝ)(hδ:0≤δ)(hA:∀e,|A e|≤δ)
    (K:ℕ)(hLK:L≤K)
    (hPL:∀x y o,((actualOrderedFrameTable D.rootL D.lift D.σL).pair x y o).length≤K)
    (hPR:∀x y o,((actualOrderedFrameTable D.rootR D.lift D.σR).pair x y o).length≤K):
    |actualFirstRecordRootedBondLinear432 D A|≤5*(K:ℝ)*δ:=by
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  have huL:∑o,WL.weight o=1:=by norm_num [WL,actualOrderedFrameTable,Fintype.card_perm,FrameOrder]
  have huR:∑o,WR.weight o=1:=by norm_num [WR,actualOrderedFrameTable,Fintype.card_perm,FrameOrder]
  have hpL:∀o,0≤WL.weight o:=by intro o;norm_num [WL,actualOrderedFrameTable]
  have hpR:∀o,0≤WR.weight o:=by intro o;norm_num [WR,actualOrderedFrameTable]
  have hL0:=actualOldNativeFrameResponseBound432 WL.site WL.pair WL.weight hpL huL A δ hδ hA K hPL
  have hR0:=actualOldNativeFrameResponseBound432 WR.site WR.pair WR.weight hpR huR A δ hδ hA K hPR
  unfold actualFirstRecordRootedBondLinear432 rootedBond
  dsimp only
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑d:ActualFirstVariableOffsetChoice L J,(1:ℝ)/(L:ℝ)^(4*J)*(5*(K:ℝ)*δ):=by
      apply Finset.sum_le_sum
      intro d _
      rw [abs_mul,abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hb:=actualOldNativeSignedLinearBound432 A δ hδ hA (WL.site (D.member d))
        (List.replicate L (.inl D.axis))
      simp only [List.length_replicate] at hb
      have hK':(L:ℝ)≤K:=by exact_mod_cast hLK
      apply abs_le.mpr
      constructor <;> nlinarith [(abs_le.mp (hL0 (D.member d))).1,(abs_le.mp (hL0 (D.member d))).2,
        (abs_le.mp (hL0 D.r0)).1,(abs_le.mp (hL0 D.r0)).2,
        (abs_le.mp (hR0 (D.member d))).1,(abs_le.mp (hR0 (D.member d))).2,
        (abs_le.mp (hR0 D.r0)).1,(abs_le.mp (hR0 D.r0)).2,
        (abs_le.mp hb).1,(abs_le.mp hb).2,mul_le_mul_of_nonneg_right hK' hδ]
    _=_:=by rw [←Finset.sum_mul,actualFirstRecordOffsetWeight432 (J:=J) hL,one_mul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootedRecordGlobalBound432
