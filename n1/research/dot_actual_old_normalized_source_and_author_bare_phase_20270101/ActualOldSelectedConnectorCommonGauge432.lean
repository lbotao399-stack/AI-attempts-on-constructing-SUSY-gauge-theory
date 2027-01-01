import ActualOldSelectedBondCommonFrameChord432
import ActualOldOrderedSampleMass432
import OriginalActualRepairedGaugeFrame851

/-! Actual common raw axial gauge g on the full lifted Box,
with one common left endpoint comparison c_y per selected
patch and the exact signed transport of the original straight
connector. Genuine frame and straight-path L1 incidence
bounds supply the remaining numerical estimate. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualCoarseBoxChord851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualReplicaParent851
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldSelectedConnectorSampleChord432
    (U:Config n)(L J p:ℕ)(hL:0<L)(hn:n=L*m)
    (hodd:2*((L-1)/2)=L-1)(hp:0<p)(hcap:J*((L-1)/2)≤(p-1)/2)
    (δF C:ℝ)(frameTag:Site m→ActualOldFrameTag432 p)
    (T:ActualOldFrameReceipts432 U L hL hn p hp δF C)
    (g:Site n→SU2)(c:Site m→SU2)(b:Link m)(d:ActualOldOffsetChoice432 L J):
    let x:=actualOldSamplePatchIndex432 L J p hodd hp hcap d
    let y':=advance b.1 b.2
    let H:=actualOldFrameTable432 U L hL hn p hp δF C frameTag T
    let s:=actualOldBondStart432 L J hL hn b d
    let u:=actualOldBondEnd432 L J hL hn b d
    let X:=actualOldBondSampleFromFrames432 U L J p hL hn hodd hp hcap δF C frameTag T b d
    chord (actualOldCommonFrame432 (c b.1) (c y') X)≤
      chord ((c b.1)⁻¹*H b.1 x*(g s)⁻¹)+
      chord (signedTransport (gaugeFrame g U) s (actualOldBondConnector432 L b))+
      chord ((c y')⁻¹*H y' x*(g u)⁻¹):=by
  dsimp only
  let x:=actualOldSamplePatchIndex432 L J p hodd hp hcap d
  let H:=actualOldFrameTable432 U L hL hn p hp δF C frameTag T
  let s:=actualOldBondStart432 L J hL hn b d
  let u:=actualOldBondEnd432 L J hL hn b d
  let y':=advance b.1 b.2
  let a:=(c b.1)⁻¹*H b.1 x*(g s)⁻¹
  let v:=signedTransport (gaugeFrame g U) s (actualOldBondConnector432 L b)
  let e:=(c y')⁻¹*H y' x*(g u)⁻¹
  have he:actualOldCommonFrame432 (c b.1) (c y')
      (actualOldBondSampleFromFrames432 U L J p hL hn hodd hp hcap δF C frameTag T b d)=
      a*v*e⁻¹:=by
    dsimp [actualOldCommonFrame432,actualOldBondSampleFromFrames432,a,v,e]
    rw [gaugeFrameRoute]
    change _=_ * (g s * signedTransport U s (actualOldBondConnector432 L b) * (g u)⁻¹) * _
    group
  rw [he]
  have h1:=nativeChordMul (a*v) e⁻¹
  have h2:=nativeChordMul a v
  rw [nativeChordInv] at h1
  exact h1.trans (add_le_add_right h2 _)

/-- True J-fold ordered sample L1 mass on arbitrary nonnegative
patch function, no implicit root sampling replacement. -/
theorem actualOldSamplePatchL1_432
    (L J p:ℕ)(hL:0<L)(hodd:2*((L-1)/2)=L-1)(hp:0<p)
    (hcap:(J+1)*((L-1)/2)≤(p-1)/2)(f:ActualOldFramePatchIndex432 p→ℝ)
    (hf:∀x,0≤f x):
    ∑d:ActualOldOffsetChoice432 L (J+1),actualOldOffsetWeight432 L (J+1) d*
      f (actualOldOrderedSamplePatch432 L J p hodd hp hcap d)≤
      ((L:ℝ)^4)⁻¹*∑x,f x:=by
  classical
  let M:=actualOldOrderedSamplePatch432 L J p hodd hp hcap
  let w:=actualOldOffsetWeight432 L (J+1)
  have he:∑d,w d*f (M d)=
      ∑x,(∑d,if M d=x then w d else 0)*f x:=by
    simp_rw [Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_eq_single (M d)]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  change ∑d,w d*f (M d)≤_
  rw [he,Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_right
    (actualOldOrderedSampleMass432 L J p hodd hp hcap hL x) (hf x))

end Step17Source.Occupied.Marked
