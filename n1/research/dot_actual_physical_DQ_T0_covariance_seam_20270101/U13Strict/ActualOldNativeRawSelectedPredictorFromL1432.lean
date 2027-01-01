import ActualOldNativeRawSelectedPredictorMeanL1432
import ActualOldNativeT0DrawL1CapPositive432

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
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualRepairPathCompatibility851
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


theorem actualOldNativePushWeightSum432 {D B:Type}[Fintype D][Fintype B]
    (d:D→B)(f:B→ℝ):
    ∑b:B,actualOldBoxPushWeight432 d b*f b=
      ∑x:D,actualOldUniformReference432 D x*f (d x):=by
  classical
  unfold actualOldBoxPushWeight432
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul,eq_comm]

/-- Original same true selected tagged frames and length-L connectors.
Frame endpoint L1 and actual straight transport L1 are the remaining
literal rectangle price inputs; decode member, push weight, and
chosen mean/sample are no longer callbacks. -/
theorem actualOldNativeRawSelectedPredictorFromL1432
    (U:Config N.val)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (g:Site N.val→SU2)(c:Site M.val→SU2)(e:Link M.val)
    (hJ:0<step.J)(hδ:0<δQ)(hδ1:δQ<1)
    (hMem:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (P1 P2 P3:ℝ)
    (h1:∑i:I,chord ((c e.1)⁻¹*rawSelectedFrame432 G U a e.1 i*(g ((G).site e.1 i))⁻¹)≤P1)
    (h2:∑i:I,chord ((c (advance e.1 e.2))⁻¹*rawSelectedFrame432 G U a (advance e.1 e.2) i*
        (g ((G).site (advance e.1 e.2) i))⁻¹)≤P2)
    (h3:∑i:I,chord (signedTransport (actualOldLocalGaugeField432 g U) ((G).site e.1 i)
        (List.replicate step.L (.inl e.2)))≤P3):
    chord ((c e.1)⁻¹*rawPredictor432 G U a b hδ1.le e*c (advance e.1 e.2))≤
      (2/δQ)*((step.L:ℝ)^4)⁻¹*(P1+P2+P3):=by
  classical
  let l:=(c e.1)⁻¹
  let r:=(c (advance e.1 e.2))⁻¹
  let X:=fun j:TagB=>chord (l*rawConnector432 G U a e j*r⁻¹)
  let A:=fun i:I=>chord (l*rawSelectedFrame432 G U a e.1 i*(g ((G).site e.1 i))⁻¹)
  let B:=fun i:I=>chord (r*rawSelectedFrame432 G U a (advance e.1 e.2) i*
        (g ((G).site (advance e.1 e.2) i))⁻¹)
  let H:=fun i:I=>chord (signedTransport (actualOldLocalGaugeField432 g U) ((G).site e.1 i)
        (List.replicate step.L (.inl e.2)))
  have hp:∀d:ActualFirstVariableOffsetChoice step.L step.J,
      X (decode e d)≤A (T.member d)+B (T.member d)+H (T.member d):=by
    intro d
    let j:=decode e d
    have he:(G).sampleLeft e j=T.member d:=hMem d
    have heR:(G).sampleRight e j=T.member d:=hMem d
    let q1:=l*rawSelectedFrame432 G U a e.1 (T.member d)*(g ((G).site e.1 (T.member d)))⁻¹
    let q2:=r*rawSelectedFrame432 G U a (advance e.1 e.2) (T.member d)*(g ((G).site (advance e.1 e.2) (T.member d)))⁻¹
    let Tline:=signedTransport (actualOldLocalGaugeField432 g U) ((G).site e.1 (T.member d)) (List.replicate step.L (.inl e.2))
    have eqX:l*rawConnector432 G U a e j*r⁻¹=q1*Tline*q2⁻¹:=by
      unfold rawConnector432 q1 q2 Tline
      rw [show (G).L=step.L from rfl,he,heR,actualOldLocalGaugeTransport432]
      have hline:endSigned ((G).site e.1 (T.member d)) (List.replicate step.L (.inl e.2))=(G).site (advance e.1 e.2) (T.member d):=by
        simpa only [he,heR] using actualOldNativeSharedRawLineEndpoint432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e j
      rw [hline]
      group
    change X j≤_
    unfold X
    rw [eqX]
    have ha:=nativeChordMul q1 Tline
    have hb:=nativeChordMul (q1*Tline) q2⁻¹
    rw [chordInv] at hb
    change chord (q1*Tline*q2⁻¹)≤chord q1+chord q2+chord Tline
    linarith
  have he:∑j:TagB,rawBondWeight432 G e j*X j=
      ∑d:ActualFirstVariableOffsetChoice step.L step.J,actualOldUniformReference432 _ d*X (decode e d):=
    actualOldNativePushWeightSum432 (decode e) X
  have hm:∑d:ActualFirstVariableOffsetChoice step.L step.J,actualOldUniformReference432 _ d*
      (A (T.member d)+B (T.member d)+H (T.member d))≤((step.L:ℝ)^4)⁻¹*(P1+P2+P3):=by
    have hcap:∀(F:I→ℝ), (∀i,0≤F i)→
        ∑d:ActualFirstVariableOffsetChoice step.L step.J,actualOldUniformReference432 _ d*F (T.member d)≤
          ((step.L:ℝ)^4)⁻¹*∑i:I,F i:=by
      intro F hF
      exact actualOldNativeDrawL1CapPositive432 step.L step.J step.hL hJ T.member T.lift T.memberLift F hF
    simp only [mul_add,Finset.sum_add_distrib]
    have hA:=hcap A (fun _=>Real.sqrt_nonneg _)
    have hB:=hcap B (fun _=>Real.sqrt_nonneg _)
    have hH:=hcap H (fun _=>Real.sqrt_nonneg _)
    have hX:0≤((step.L:ℝ)^4)⁻¹:=by positivity
    exact (add_le_add (add_le_add (hA.trans (mul_le_mul_of_nonneg_left h1 hX))
      (hB.trans (mul_le_mul_of_nonneg_left h2 hX))) (hH.trans (mul_le_mul_of_nonneg_left h3 hX))).trans_eq (by ring)
  have hSum:∑j:TagB,rawBondWeight432 G e j*X j≤((step.L:ℝ)^4)⁻¹*(P1+P2+P3):=by
    rw [he]
    exact (Finset.sum_le_sum (fun d _=>mul_le_mul_of_nonneg_left (hp d) (actualOldUniformReferenceNonneg432 _ d))).trans hm
  have hQ:=actualOldNativeRawSelectedPredictorMeanL1432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a b e l r hδ hδ1
  have hfinal:=hQ.trans (show (2/δQ)*∑j:TagB,rawBondWeight432 G e j*X j≤(2/δQ)*((step.L:ℝ)^4)⁻¹*(P1+P2+P3) from by
    have hh:=mul_le_mul_of_nonneg_left hSum (show 0≤2/δQ by positivity)
    exact hh.trans_eq (by ring))
  simpa only [l,r,inv_inv] using hfinal

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSelectedPredictorFromL1432
