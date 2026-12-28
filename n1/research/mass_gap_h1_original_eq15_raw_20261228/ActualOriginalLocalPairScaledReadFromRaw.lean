import XuGap.ActualNativeEq15ScaledRead
import XuGap.ActualOriginalRowModelFromRaw
import XuGap.ActualOriginalLocalPairFromEq15
noncomputable section
open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)
namespace ActualUltraPreHilbert
variable (U : Ultrafilter ℕ) (hU : (U:Filter ℕ)≤atTop)
variable (e : ℕ→ℝ) (hp : ∀ i,0<e i)
variable (i:ι) (f g:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (hg:HasCompactSupport (⇑g:Momentum→ℂ))
variable (hfg:∀ x:Momentum,g x=star (f x))
variable (hRf:tsupport f⊆closedBall 0 4) (hRg:tsupport g⊆closedBall 0 4)
variable (a : ℕ→ℂ)
variable (dF dG : ℕ)
variable (hF : ActualRawEq13 S e (actualScaledReadF X e i f a) dF)
variable (hG : ActualRawEq13 S e (actualScaledReadG X e i g a) dG)
variable (dFV dGV : ℂ→ℕ)
variable (hFV : ∀ z:ℂ, ActualRawEq13 S e (actualOriginalScaledVariation S (fun n=>(e n)⁻¹)
  (X.fields.susy.spin z) (X.fields.parity i) (actualScaledReadF X e i f a)) (dFV z))
variable (hGV : ∀ z:ℂ, ActualRawEq13 S e (actualOriginalScaledVariation S (fun n=>(e n)⁻¹)
  (X.fields.susy.spin z) (X.fields.parity i) (actualScaledReadG X e i g a)) (dGV z))
variable (hW : ∀ n:ℕ,∀ x:Momentum,∀ z:ℂ,∀ q:Bool,∀ j:ι,∀ k:SpaceTest,
      HasCompactSupport (⇑k:Momentum→ℂ)→tsupport k⊆closedBall x (4*(e n)⁻¹)→X.fields.parity j=q →
      gradedDiff (X.fields.susy.spin z) (X.fields.smear j k).act q∈
        actualLocalLinearRow X.fields (closedBall x (4*(e n)⁻¹)) (!q))
variable (hPoint : ∀ m:ℕ,Tendsto (fun n=>‖star (a n) • physicalPoint
  (X.fields.form (X.fields.conjugate i)) (e n*m) 0 X.fields.vacuum‖) atTop (𝓝 0))

include hU hf hg hfg hRf hRg hFV hGV hW hPoint in
theorem actualOriginalLocalPair_scaledRead_fromRaw (r:ℝ) (hr:0<r) :
    let F:=actualScaledReadF X e i f a
    let G:=actualScaledReadG X e i g a
    let HF:=actualOriginalRowModel_fromRawEq13 S e hp F dF hF
    let HG:=actualOriginalRowModel_fromRawEq13 S e hp G dG hG
    ∃ L:OriginalLocalPair S e (fun n=>(hp n).le),
      L.act U S e (fun n=>(hp n).le) hp=actualOriginalNativeField U S e hp F HF ∧
      L.back U S e (fun n=>(hp n).le) hp=actualOriginalNativeField U S e hp G HG ∧
      L.sourceAverage U S e (fun n=>(hp n).le) (fun x=>(actualPositiveWeight x).re) r := by
  let F:=actualScaledReadF X e i f a
  let G:=actualScaledReadG X e i g a
  let HF:=actualOriginalRowModel_fromRawEq13 S e hp F dF hF
  let HG:=actualOriginalRowModel_fromRawEq13 S e hp G dG hG
  let HFV (z:ℂ):=actualOriginalRowModel_fromRawEq13 S e hp
    (actualOriginalScaledVariation S (fun n=>(e n)⁻¹) (X.fields.susy.spin z) (X.fields.parity i) F) (dFV z) (hFV z)
  let HGV (z:ℂ):=actualOriginalRowModel_fromRawEq13 S e hp
    (actualOriginalScaledVariation S (fun n=>(e n)⁻¹) (X.fields.susy.spin z) (X.fields.parity i) G) (dGV z) (hGV z)
  have hFG := actualScaledRead_formal X e hp i f g hf hg hfg a
  have hRoster (n:ℕ) : ActualOriginalLocalRoster X (F n) (G n) (X.fields.parity i) (e n)⁻¹ :=
    actualScaledOriginalLocalRoster X i f g hf hg hRf hRg (e n) (hp n) (a n) (star (a n)) (hW n)
  exact actualOriginalLocalPair_fromEq15 U hU S X e hp F G HF HG hFG (X.fields.parity i)
    HFV HGV hRoster (X.fields.conjugate i) g hg (fun n=>star (a n)) (fun _=>rfl) hPoint
    (actualOriginalSquare_graph_fromRows S X e hp F G HG hFG) r hr

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalLocalPair_scaledRead_fromRaw
end ActualUltraPreHilbert
end XuGap