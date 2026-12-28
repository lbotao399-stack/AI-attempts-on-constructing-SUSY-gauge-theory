import XuGap.ActualOriginalLowpassFromRows
import XuGap.ActualOriginalSquareMeanEventual
import XuGap.ActualNativeEffectFromOriginalEq15
import XuGap.ActualNativePositiveBroadMean
import XuGap.ActualVacuumCenteredSquareConstant
import XuGap.ActualOriginalVacuumFromEq11
import XuGap.ActualOriginalLocalRoster
noncomputable section
set_option maxHeartbeats 1200000
open Filter Topology MeasureTheory Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι L : Type*} [Group L] [TopologicalSpace L]
variable (U : Ultrafilter ℕ) (hU : (U:Filter ℕ)≤atTop)
variable (S : JointSpectrum H) (X : ContinuumSector S L ι)
variable (e : ℕ→ℝ) (hp : ∀ i,0<e i)
variable (F G : ℕ→Module.End ℂ S.resolution.smooth)
variable (HF : OriginalRowModel S e hp F) (HG : OriginalRowModel S e hp G)
variable (hFG : ∀ i (u v:S.resolution.smooth),⟪(F i u:H),(v:H)⟫_ℂ=⟪(u:H),(G i v:H)⟫_ℂ)
variable (p : Bool)
variable (HFV : ∀ z:ℂ, OriginalRowModel S e hp (actualOriginalScaledVariation S (fun i=>(e i)⁻¹) (X.fields.susy.spin z) p F))
variable (HGV : ∀ z:ℂ, OriginalRowModel S e hp (actualOriginalScaledVariation S (fun i=>(e i)⁻¹) (X.fields.susy.spin z) p G))
variable (hRoster : ∀ i,ActualOriginalLocalRoster X (F i) (G i) p (e i)⁻¹)
variable (l : ι) (f : SpaceTest) (hf : HasCompactSupport (⇑f:Momentum→ℂ)) (a : ℕ→ℂ)
variable (hG : ∀ i,G i=a i • (X.fields.smear l (actualScaleProfile (e i) f)).act)
variable (hPoint : ∀ n:ℕ,Tendsto
    (fun i=>‖a i • physicalPoint (X.fields.form l) (e i*n) 0 X.fields.vacuum‖) atTop (𝓝 0))

include hU HFV HGV hRoster hG hf hPoint in
theorem actualNativeEq15_positive_sameSource
    (hCC : ∀ i,∃ (m:ℕ) (C:ℝ),
      (∀ u v:S.resolution.smooth,Continuous (fun x=>⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X (F i) (G i)) v:H)⟫_ℂ)) ∧
      (∀ x (u v:S.resolution.smooth),‖⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X (F i) (G i)) v:H)⟫_ℂ‖≤
        C*S.resolution.pieces.p m u*S.resolution.pieces.p m v))
    (m:ℕ) (t:ℝ) (ht:0<t) :
    let T:=actualJointSpectrum U S e (fun i=>(hp i).le) hp
    let A:=(actualFieldGraph T.resolution.smooth (actualOriginalNativeField U S e hp F HF)
      (actualOriginalNativeField U S e hp G HG) T.resolution.dense
      (actualOriginalNativeField_formal U S e hp F G HF HG hFG)).effect t
    ∃ C:ℝ,0≤C ∧ ∀ τ:ℝ,0<τ→∀ x,T.cut m x=x →
      (actualSpatialQuadratic T A (actualPositiveFrequencyMeasure τ) x).re≤C*√τ*‖x‖^2 := by
  let c (i:ℕ):ℝ := ‖(G i X.fields.vacuum:H)‖^2
  let B:=actualOriginalCenterEnd S F G c
  let M:=m+1
  have hM : 0<M := Nat.succ_pos _
  have hZero : Tendsto c (U:Filter ℕ) (𝓝 0) :=
    (actualOriginalVacuum_zero_fromPoint S e hp G HG X l f hf a hG hPoint).mono_left hU
  obtain ⟨Y,hY⟩ := actualOriginalCenteredCut_exists S X e hp M F G hFG HF HG c
  have hLoc (i:ℕ) (z:ℂ) (x:Momentum) (y w:Spatial) (hy:24<‖w-y‖) :
      Commute (oddDiff (X.fields.susy.spin z) (S.shiftCore ((e i)⁻¹ • (x+spaceVector y)) (B i)))
        (S.shiftCore ((e i)⁻¹ • (x+spaceVector w)) (B i)) ∧
      Commute (oddDiff ((X.fields.susy.spin z)*(X.fields.susy.spin z)) (S.shiftCore ((e i)⁻¹ • (x+spaceVector y)) (B i)))
        (S.shiftCore ((e i)⁻¹ • (x+spaceVector w)) (B i)) :=
    actualOriginalLocalRoster_product X (F i) (G i) p (e i)⁻¹ (inv_pos.mpr (hp i)) (↑(c i):ℂ) (hRoster i) z x y w hy
  have hScalar (i:ℕ) (k:𝓢(Momentum,ℂ)) (τ:ℝ) (_hτ:0<τ) (u v:S.resolution.smooth) :
      ExcludesConstant (spaceSmear k (fun x=>⟪(u:H),(S.shiftCore x (B i) v:H)⟫_ℂ) τ) := by
    obtain ⟨n,D,hCont,hBound⟩ := hCC i
    exact actualVacuumCenteredSquare_constant X (F i) (G i) (hFG i) (4*(e i)⁻¹) p
      (fun x=>( (hRoster i).fields x).1) (fun x=>((hRoster i).fields x).2) k τ u v n D hCont hBound
  obtain ⟨C,hC,hLow⟩ := actualOriginalLowpass_fromEq13 S X e hp M hM F G hFG HF HG c Y hY p HFV HGV 24 hLoc hScalar
  obtain ⟨D,hD,hNorm⟩ := originalNativeColumn_uniform S e hp G HG.bounds.1 HG.bounds.2 M
  let C₁ := shellCost actualPositiveFreq*C
  have hC₁ : 0≤C₁ := mul_nonneg (shellCost_nonneg _) hC
  refine ⟨(C₁+1)/t^2,by positivity,fun τ hτ x hx=>?_⟩
  let μ:=actualPositiveFrequencyMeasure τ
  letI : IsProbabilityMeasure μ := actualPositiveFrequencyMeasure_mass τ
  have hL (i:ℕ) : ‖shellRead actualPositiveFreq τ (S.moving (Y i) (e i*M) (e i)⁻¹)‖≤C₁*√τ := by
    exact (hLow i hτ actualPositiveFreq (fun k hk=>(actualPositiveFreq_support k hk).trans (by norm_num))).trans_eq (by unfold C₁;ring)
  have hO (u:ActualUltraPreHilbert U S e (fun i=>(hp i).le))
      (hu:∀ i,S.cut (e i*(m+1:ℕ)) (u.seq.val i)=u.seq.val i) :=
    actualOriginalSquareMean_eventual U S e hp X.fields.susy X.energy F G hFG M hM c Y hY
      (fun i=>⟨D,hNorm i⟩) hZero hτ hL u.seq.val hu
  have hE := (actualNativeEffect_positive_fromOriginal U S e hp F G HF HG hFG m t ht μ
    ((C₁+1)*√τ) hO x hx).2
  exact hE.trans_eq (by ring)

#print axioms XuGap.ActualUltraPreHilbert.actualNativeEq15_positive_sameSource
end ActualUltraPreHilbert
end XuGap