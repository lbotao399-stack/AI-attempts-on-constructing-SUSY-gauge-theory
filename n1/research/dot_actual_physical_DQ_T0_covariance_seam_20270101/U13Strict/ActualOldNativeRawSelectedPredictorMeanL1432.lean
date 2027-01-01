import ActualOldNativeRawTransformedQChord432

/-! Actual original (10.4) mean/sample branch: the prescribed
common frame weighted connector L1 gives a bound for the same raw
chosen predictor. Both min and sampled branches, no small-field
assumption and no reselecting an independent minimizer. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualNativeQuaternionChord851 XuGap.ActualPredictorTrueMean851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn

theorem actualOldNativeCompactChordLeTwo432 (u:SU2):chord u≤2:=by
  have h:=chord_sq u
  have hn:=physicalUnitNorm u
  have h0:0≤chord u:=Real.sqrt_nonneg _
  have h1:-1≤(fundamental u 0 0).re:=by nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).re,sq_nonneg (fundamental u 0 1).im]
  nlinarith

theorem actualOldNativeRawSelectedPredictorMeanL1432
    (U:Config N.val)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (e:Link M.val)(l r:SU2)(hδ:0<δQ)(hδ1:δQ<1):
    chord (l*rawPredictor432 G U a b hδ1.le e*r⁻¹)≤
      (2/δQ)*∑j:TagB,rawBondWeight432 G e j*chord (l*rawConnector432 G U a e j*r⁻¹):=by
  classical
  let X:=rawConnector432 G U a e
  let Xg:=fun j:TagB=>l*X j*r⁻¹
  let w:=rawBondWeight432 G e
  let p:=rawPredictor432 G U a b hδ1.le e
  let A:=∑j:TagB,w j*chord (Xg j)
  have hw:∀j,0≤w j:=rawBondWeightNonneg432 G e
  have hs:∑j,w j=1:=rawBondWeightUnit432 G e
  have hA:0≤A:=by dsimp [A]; exact Finset.sum_nonneg (fun j _=>mul_nonneg (hw j) (Real.sqrt_nonneg _))
  change chord (l*p*r⁻¹)≤(2/δQ)*A
  by_cases hpass:rawBondOK432 G U a e
  · have hmin:∀q:SU2,actualObjective X w p≤actualObjective X w q:=by
      intro q
      unfold p rawPredictor432 rawSelectedBond432
      rw [dif_pos hpass]
      exact (actualUniqueMean X w hs (rawBondOKNonzero432 G U a e hδ1.le hpass) q).1
    have hmg:∀q:SU2,actualObjective Xg w (l*p*r⁻¹)≤actualObjective Xg w q:=by
      intro q
      have h1:=actualOldNativeBondObjectiveGauge432 X Xg w l r p (fun _=>rfl)
      have h2:=actualOldNativeBondObjectiveGauge432 X Xg w l r (l⁻¹*q*r) (fun _=>rfl)
      rw [show l*(l⁻¹*q*r)*r⁻¹=q by group] at h2
      rw [h1,h2]
      exact hmin _
    have hgood:∃q:SU2,actualObjective Xg w q/2<δQ:=by
      obtain ⟨q,hq⟩:=(rawBondOKActualCost432 G U a e hδ1.le).mp hpass
      exact ⟨l*q*r⁻¹,by rw [actualOldNativeBondObjectiveGauge432 X Xg w l r q (fun _=>rfl)];exact hq⟩
    have hz:actualAvg Xg w≠0:=(actualSuccessfulMeanGap Xg w hs δQ hδ1 hgood).2
    have hnorm:=actualUniqueMean Xg w hs hz (l*p*r⁻¹)
    have he:actualObjective Xg w (l*p*r⁻¹)=actualObjective Xg w (normalizedGroup (actualAvg Xg w) hz):=
      le_antisymm (hmg _) hnorm.1
    rw [hnorm.2 he]
    have hh:chord (normalizedGroup (actualAvg Xg w) hz)≤2*A:=actualMeanChord Xg w hw hs hz
    exact hh.trans (mul_le_mul_of_nonneg_right (by apply (le_div_iff₀ hδ).mpr;linarith) hA)
  · have hbad:δQ≤actualObjective Xg w 1/2:=by
      by_contra! h
      apply hpass
      apply (rawBondOKActualCost432 G U a e hδ1.le).mpr
      refine ⟨l⁻¹*r,?_⟩
      have he:=actualOldNativeBondObjectiveGauge432 X Xg w l r (l⁻¹*r) (fun _=>rfl)
      rw [show l*(l⁻¹*r)*r⁻¹=1 by group] at he
      rwa [←he]
    have hupper:actualObjective Xg w 1/2≤A:=by
      unfold actualObjective A
      apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [one_mul,XuGap.ActualRepairPathCompatibility851.chordInv]
      have hh:chord (Xg j)≤2:=actualOldNativeCompactChordLeTwo432 _
      have hn:0≤chord (Xg j):=Real.sqrt_nonneg _
      nlinarith [mul_nonneg (hw j) (mul_nonneg hn (sub_nonneg.mpr hh))]
    have h2:2≤(2/δQ)*A:=by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hδ).mpr (by linarith [hbad.trans hupper])
    unfold p rawPredictor432 rawSelectedBond432
    rw [dif_neg hpass]
    exact (actualOldNativeCompactChordLeTwo432 _).trans h2

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSelectedPredictorMeanL1432
