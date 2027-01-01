import ActualOldStraightConnectorIncidence432

/-! Actual selected connector L1 root price on the true common
axial chart. The two frame sums and one full straight-read
physical bond sum are the literal geometric (10.2)-(10.3)
supplier. One normalized J-fold mass, L occurrences for the
straight connector, exact protected OR fallback Q. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldSelectedBondBoxL1_432
    (U:Config n)(L J p:ℕ)(hL:0<L)(hn:n=L*m)
    (hodd:2*((L-1)/2)=L-1)(hp:0<p)(hpn:p≤n)(hcap:(J+1)*((L-1)/2)≤(p-1)/2)
    (δF C δQ:ℝ)(hδ:0<δQ)(hδQ:δQ<1)
    (frameTag:Site m→ActualOldFrameTag432 p)
    (T:ActualOldFrameReceipts432 U L hL hn p hp δF C)
    (g:Site n→SU2)(c:Site m→SU2)(b:Link m)(bondTag:ActualOldOffsetChoice432 L (J+1))
    (Kf Kg P:ℝ)(hP:0≤P)
    (frameBound:∀ y∈({b.1,advance b.1 b.2}:Finset (Site m)),
      (∑x:ActualOldFramePatchIndex432 p,
        chord ((c y)⁻¹*(actualOldFrameTable432 U L hL hn p hp δF C frameTag T y x)*
          (g (actualOldFramePatchSite432 (fineCenter L hL hn y) p x))⁻¹))
        ≤Kf*(L:ℝ)^2*P)
    (straightBound:
      (∑e∈actualOldStraightPatchReadSet432 (fineCenter L hL hn b.1) p L b.2,
        chord (gaugeFrame g U e))≤Kg*(L:ℝ)*P):
    chord (actualOldCommonFrame432 (c b.1) (c (advance b.1 b.2))
      (actualOldBondQFromFrames432 U L (J+1) p hL hn hodd hp hcap
        δF C δQ hδQ frameTag T b bondTag))≤
      (2/δQ)*(2*Kf+Kg)*((L:ℝ)^2)⁻¹*P:=by
  classical
  let H:=actualOldFrameTable432 U L hL hn p hp δF C frameTag T
  let X:=actualOldBondSampleFromFrames432 U L (J+1) p hL hn hodd hp hcap δF C frameTag T b
  let y:=b.1
  let z:=advance b.1 b.2
  let x:=actualOldOrderedSamplePatch432 L J p hodd hp hcap
  let f:=fun y x=>chord ((c y)⁻¹*H y x*(g (actualOldFramePatchSite432 (fineCenter L hL hn y) p x))⁻¹)
  let s:=fun x=>chord (signedTransport (gaugeFrame g U)
    (actualOldFramePatchSite432 (fineCenter L hL hn y) p x) (actualOldBondConnector432 L b))
  let w:=actualOldOffsetWeight432 L (J+1)
  have hsample:∀d,chord (actualOldCommonFrame432 (c y) (c z) (X d))≤
      f y (x d)+s (x d)+f z (x d):=by
    intro d
    have h:=actualOldSelectedConnectorSampleChord432 U L (J+1) p hL hn hodd hp hcap
      δF C frameTag T g c b d
    dsimp only at h
    rw [actualOldSampleStartOnPatch432 L (J+1) p hL hn hodd hp hcap,
      actualOldSampleEndOnPatch432 L (J+1) p hL hn hodd hp hcap] at h
    exact h
  have hw:∀d,0≤w d:=fun d=>inv_nonneg.mpr (by positivity)
  have hleft:=actualOldSamplePatchL1_432 L J p hL hodd hp hcap (f y) (fun _=>Real.sqrt_nonneg _)
  have hright:=actualOldSamplePatchL1_432 L J p hL hodd hp hcap (f z) (fun _=>Real.sqrt_nonneg _)
  have hmid:=actualOldSamplePatchL1_432 L J p hL hodd hp hcap s (fun _=>Real.sqrt_nonneg _)
  have hstraight:∑u,s u≤Kg*(L:ℝ)^2*P:=by
    have h:=actualOldStraightPatchChordIncidence432 (gaugeFrame g U) (fineCenter L hL hn y) p L hpn b.2
    refine h.trans ?_
    have hh:=mul_le_mul_of_nonneg_left straightBound (show 0≤(L:ℝ) by positivity)
    simpa [s,y,actualOldBondConnector432,pow_two,mul_assoc,mul_left_comm,mul_comm] using hh
  have hfleft:∑u,f y u≤Kf*(L:ℝ)^2*P:=frameBound y (by simp [y])
  have hfright:∑u,f z u≤Kf*(L:ℝ)^2*P:=frameBound z (by simp [z])
  have hs:∑d,w d*chord (actualOldCommonFrame432 (c y) (c z) (X d))≤
      (2*Kf+Kg)*((L:ℝ)^2)⁻¹*P:=by
    calc
      _≤∑d,w d*(f y (x d)+s (x d)+f z (x d)):=
        Finset.sum_le_sum (fun d _=>mul_le_mul_of_nonneg_left (hsample d) (hw d))
      _≤((L:ℝ)^4)⁻¹*(Kf*(L:ℝ)^2*P+Kg*(L:ℝ)^2*P+Kf*(L:ℝ)^2*P):=by
        simp only [mul_add,Finset.sum_add_distrib]
        linarith [hleft.trans (mul_le_mul_of_nonneg_left hfleft (by positivity : 0≤((L:ℝ)^4)⁻¹)),
          hright.trans (mul_le_mul_of_nonneg_left hfright (by positivity : 0≤((L:ℝ)^4)⁻¹)),
          hmid.trans (mul_le_mul_of_nonneg_left hstraight (by positivity : 0≤((L:ℝ)^4)⁻¹))]
      _=_:=by
        have h0:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
        field_simp [h0]
        <;> ring
  have hQ:=actualOldBondQFromFramesCommonChord432 U L (J+1) p hL hn hodd hp hcap
    δF C δQ hδ hδQ frameTag T b bondTag (c y) (c z)
  dsimp only at hQ
  exact hQ.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hs (show 0≤2/δQ by positivity))

end Step17Source.Occupied.Marked
