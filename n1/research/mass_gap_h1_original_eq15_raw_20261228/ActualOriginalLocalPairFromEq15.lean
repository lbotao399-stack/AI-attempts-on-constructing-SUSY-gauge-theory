import XuGap.ActualOriginalLowpassFromRows
import XuGap.ActualOriginalSquareMeanEventual
import XuGap.ActualNativeEffectFromOriginalEq15
import XuGap.ActualNativePositiveBroadMean
import XuGap.ActualPositiveProfileMeasureEq
import XuGap.ActualOriginalLocalPair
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

include hU HF HG hFG HFV HGV hRoster hG hf hPoint in
theorem actualOriginalEq15_eventual_sameSource
    (hCC : ∀ i,∃ (m:ℕ) (C:ℝ),
      (∀ u v:S.resolution.smooth,Continuous (fun x=>⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X (F i) (G i)) v:H)⟫_ℂ)) ∧
      (∀ x (u v:S.resolution.smooth),‖⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X (F i) (G i)) v:H)⟫_ℂ‖≤
        C*S.resolution.pieces.p m u*S.resolution.pieces.p m v))
    (m:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ τ:ℝ,0<τ→∀ v:ℕ→H,
      (∀ i,S.cut (e i*(m+1:ℕ)) (v i)=v i) →
      ∀ᶠ i in (U:Filter ℕ),
        (∫ z,‖originalUncutColumn S e G (m+1) i (S.U ((e i)⁻¹ • (-z)) (v i))‖^2
          ∂actualPositiveFrequencyMeasure τ)≤C*√τ*‖v i‖^2 := by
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
  refine ⟨C₁+1,by positivity,fun τ hτ v hv=>?_⟩
  have hL (i:ℕ) : ‖shellRead actualPositiveFreq τ (S.moving (Y i) (e i*M) (e i)⁻¹)‖≤C₁*√τ := by
    exact (hLow i hτ actualPositiveFreq (fun k hk=>(actualPositiveFreq_support k hk).trans (by norm_num))).trans_eq (by unfold C₁;ring)
  exact actualOriginalSquareMean_eventual U S e hp X.fields.susy X.energy F G hFG M hM c Y hY
    (fun i=>⟨D,hNorm i⟩) hZero hτ hL v hv

include hU HF HG hFG HFV HGV hRoster hG hf hPoint in
theorem actualOriginalLocalPair_fromEq15
    (hCC : ∀ i,∃ (m:ℕ) (C:ℝ),
      (∀ u v:S.resolution.smooth,Continuous (fun x=>⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X (F i) (G i)) v:H)⟫_ℂ)) ∧
      (∀ x (u v:S.resolution.smooth),‖⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X (F i) (G i)) v:H)⟫_ℂ‖≤
        C*S.resolution.pieces.p m u*S.resolution.pieces.p m v))
    (r:ℝ) (hr:0<r) :
    ∃ L:OriginalLocalPair S e (fun i=>(hp i).le),
      L.act U S e (fun i=>(hp i).le) hp=actualOriginalNativeField U S e hp F HF ∧
      L.back U S e (fun i=>(hp i).le) hp=actualOriginalNativeField U S e hp G HG ∧
      L.sourceAverage U S e (fun i=>(hp i).le) (fun x=>(actualPositiveWeight x).re) r := by
  obtain ⟨C,hC,hNorm⟩ := originalNativeColumn_uniform S e hp G HG.bounds.1 HG.bounds.2 2
  obtain ⟨K,hK,hTail⟩ := actualOriginalColumn_tail_fromRows S e hp G HG 2 C hNorm
  let A : OriginalLocalPair S e (fun i=>(hp i).le) :=
    ⟨F,G,hFG,HF.bounds.1,HF.bounds.2,HG.bounds.1,HG.bounds.2,HF.degree,HG.degree,
      HF.rows,HG.rows,C,K,hC,hK,hNorm,hTail⟩
  refine ⟨A,rfl,rfl,?_⟩
  obtain ⟨D,hD,hB⟩ := actualOriginalEq15_eventual_sameSource U hU S X e hp F G HF HG hFG p
    HFV HGV hRoster l f hf a hG hPoint hCC 1
  refine ⟨D/√r,by positivity,fun τ hτ u hu=>?_⟩
  rw [actualProfileMeasure_eqPositive hτ hr]
  have h := hB (τ/r) (div_pos hτ hr) u.seq.val hu
  filter_upwards [h] with i hi
  exact hi.trans_eq (by rw [Real.sqrt_div hτ.le];ring)

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalEq15_eventual_sameSource
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalLocalPair_fromEq15
end ActualUltraPreHilbert
end XuGap