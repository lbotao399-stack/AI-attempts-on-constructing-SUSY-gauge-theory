import XuGap.ActualOriginalLocalPairFromEq15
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
theorem actualOriginalLocalPair_fromEq15_exact
    (hCC : ∀ i,∃ (m:ℕ) (C:ℝ),
      (∀ u v:S.resolution.smooth,Continuous (fun x=>⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X (F i) (G i)) v:H)⟫_ℂ)) ∧
      (∀ x (u v:S.resolution.smooth),‖⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X (F i) (G i)) v:H)⟫_ℂ‖≤
        C*S.resolution.pieces.p m u*S.resolution.pieces.p m v))
    (r:ℝ) (hr:0<r) :
    ∃ L:OriginalLocalPair S e (fun i=>(hp i).le),
      L.F=F ∧ L.G=G ∧
      L.act U S e (fun i=>(hp i).le) hp=actualOriginalNativeField U S e hp F HF ∧
      L.back U S e (fun i=>(hp i).le) hp=actualOriginalNativeField U S e hp G HG ∧
      L.sourceAverage U S e (fun i=>(hp i).le) (fun x=>(actualPositiveWeight x).re) r := by
  obtain ⟨C,hC,hNorm⟩ := originalNativeColumn_uniform S e hp G HG.bounds.1 HG.bounds.2 2
  obtain ⟨K,hK,hTail⟩ := actualOriginalColumn_tail_fromRows S e hp G HG 2 C hNorm
  let A : OriginalLocalPair S e (fun i=>(hp i).le) :=
    ⟨F,G,hFG,HF.bounds.1,HF.bounds.2,HG.bounds.1,HG.bounds.2,HF.degree,HG.degree,
      HF.rows,HG.rows,C,K,hC,hK,hNorm,hTail⟩
  refine ⟨A,rfl,rfl,rfl,rfl,?_⟩
  obtain ⟨D,hD,hB⟩ := actualOriginalEq15_eventual_sameSource U hU S X e hp F G HF HG hFG p
    HFV HGV hRoster l f hf a hG hPoint hCC 1
  refine ⟨D/√r,by positivity,fun τ hτ u hu=>?_⟩
  rw [actualProfileMeasure_eqPositive hτ hr]
  have h := hB (τ/r) (div_pos hτ hr) u.seq.val hu
  filter_upwards [h] with i hi
  exact hi.trans_eq (by rw [Real.sqrt_div hτ.le];ring)

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalLocalPair_fromEq15_exact
end ActualUltraPreHilbert
end XuGap