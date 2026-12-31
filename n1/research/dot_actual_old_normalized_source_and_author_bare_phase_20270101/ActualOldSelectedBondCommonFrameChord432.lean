import ActualOldSelectedFrameBondSource432
import OriginalActualCoarseBoxChord851

/-! Literal original selected old predictor in any common
endpoint frame. Actual success/fallback decision uses complete
ordered J-fold sample objective; exact rotation of minimizer
or same held sample, no reselect. Uniform L1 chord comparison
with actual transformed sample average. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualPredictorBranchChord851
  XuGap.ActualCoarseBoxChord851
open scoped BigOperators
variable {A:Type}[Fintype A]

def actualOldCommonFrame432(l r u:SU2):SU2:=l⁻¹*u*r

theorem actualOldCommonFrameObjective432(X:A→SU2)(w:A→ℝ)(l r q:SU2):
    actualObjective (fun a=>actualOldCommonFrame432 l r (X a)) w
      (actualOldCommonFrame432 l r q)=actualObjective X w q:=by
  unfold actualObjective
  apply Finset.sum_congr rfl
  intro a _
  have h:actualOldCommonFrame432 l r q*(actualOldCommonFrame432 l r (X a))⁻¹=
      l⁻¹*(q*(X a)⁻¹)*(l⁻¹)⁻¹:=by unfold actualOldCommonFrame432; group
  rw [h,nativeChordConjugate]

/-- Actual successful mean re-expressed in any endpoint
frame, or actual fallback after the exact failed objective.
Q in the successful branch is the literal minimizer.
The failed branch needs no assumption of closeness. -/
theorem actualOldCommonFrameSelectedChord432
    (X:A→SU2)(w:A→ℝ)(hw:∀a,0≤w a)(hs:∑a,w a=1)
    (δ:ℝ)(hδ:0<δ)(hδ1:δ<1)(l r:SU2)(Q:SU2)
    (hPass: (∃q:SU2,actualObjective X w q/2<δ)→∀q:SU2,actualObjective X w Q≤actualObjective X w q):
    chord (actualOldCommonFrame432 l r Q)≤
      (2/δ)*(∑a,w a*chord (actualOldCommonFrame432 l r (X a))):=by
  classical
  let W:=fun a=>actualOldCommonFrame432 l r (X a)
  let Q':=actualOldCommonFrame432 l r Q
  by_cases hp:∃q:SU2,actualObjective X w q/2<δ
  · obtain ⟨q,hq⟩:=hp
    have hp' : ∃q':SU2,actualObjective W w q'/2<δ:=
      ⟨actualOldCommonFrame432 l r q,by simpa [W,actualOldCommonFrameObjective432] using hq⟩
    have havg:actualAvg W w≠0:=(actualSuccessfulMeanGap W w hs δ hδ1 hp').2
    have hmin:∀q':SU2,actualObjective W w Q'≤actualObjective W w q':=by
      intro q'
      let q0:=l*q'*r⁻¹
      have he:actualOldCommonFrame432 l r q0=q':=by unfold actualOldCommonFrame432 q0; group
      rw [←he]
      simpa [W,Q',actualOldCommonFrameObjective432] using hPass ⟨q,hq⟩ q0
    have he:Q'=normalizedGroup (actualAvg W w) havg:=
      (actualUniqueMean W w hs havg Q').2
        (le_antisymm (hmin _) (actualUniqueMean W w hs havg Q').1)
    have h0:=actualMeanChord W w hw hs havg
    rw [←he] at h0
    have hnonneg:0≤∑a,w a*chord (W a):=
      Finset.sum_nonneg (fun a _=>mul_nonneg (hw a) (Real.sqrt_nonneg _))
    have hc:2≤2/δ:=(le_div_iff₀ hδ).2 (by linarith)
    exact h0.trans (mul_le_mul_of_nonneg_right hc hnonneg)
  · have hfail:δ≤actualObjective W w 1/2:=by
      have h0:=not_lt.mp (fun hh=>hp ⟨l*r⁻¹,hh⟩)
      have he:actualOldCommonFrame432 l r (l*r⁻¹)=1:=by unfold actualOldCommonFrame432; group
      rw [←actualOldCommonFrameObjective432 X w l r (l*r⁻¹),he] at h0
      exact h0
    have hsum:actualObjective W w 1/2=∑a,w a*(chord (W a)^2/2):=by
      unfold actualObjective
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      simp [nativeChordInv]
      ring
    exact sampleBranchChord W w hw δ hδ (by rwa [hsum] at hfail) Q'

variable {n m:ℕ}[NeZero n][NeZero m]

/-- Exact original frame-indexed predictor Q, constructed on the
actual raw field and same physical frame/tag table. -/
theorem actualOldBondQFromFramesCommonChord432
    (U:Config n)(L J p:ℕ)(hL:0<L)(hn:n=L*m)
    (hodd:2*((L-1)/2)=L-1)(hp:0<p)(hcap:J*((L-1)/2)≤(p-1)/2)
    (δF C δQ:ℝ)(hδ:0<δQ)(hδQ:δQ<1)(frameTag:Site m→ActualOldFrameTag432 p)
    (T:ActualOldFrameReceipts432 U L hL hn p hp δF C)
    (b:Link m)(bondTag:ActualOldOffsetChoice432 L J)(l r:SU2):
    let X:=actualOldBondSampleFromFrames432 U L J p hL hn hodd hp hcap δF C frameTag T b
    let Q:=actualOldBondQFromFrames432 U L J p hL hn hodd hp hcap δF C δQ hδQ frameTag T b bondTag
    chord (actualOldCommonFrame432 l r Q)≤
      (2/δQ)*(∑a,actualOldOffsetWeight432 L J a*chord (actualOldCommonFrame432 l r (X a))):=by
  dsimp only
  apply actualOldCommonFrameSelectedChord432 _ _ (fun _=>inv_nonneg.mpr (by positivity))
    (actualOldOffsetWeightSum432 L J hL) δQ hδ hδQ l r _
  intro h q
  simp only [actualOldBondQFromFrames432,h,dif_pos]
  exact (actualUniqueMean _ _ (actualOldOffsetWeightSum432 L J hL)
    (actualSuccessfulMeanGap _ _ (actualOldOffsetWeightSum432 L J hL) δQ hδQ h).2 q).1

end Step17Source.Occupied.Marked
