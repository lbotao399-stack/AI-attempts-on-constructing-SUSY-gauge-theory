import XuGap.ActualScaledOriginalLocalRoster
import XuGap.ActualNativeEq15SameSource
import XuGap.ActualOriginalSquareGraphFromRows
noncomputable section
open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)

theorem actualScaledSmear_formal (i:ι) (f g:SpaceTest)
    (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (hg:HasCompactSupport (⇑g:Momentum→ℂ))
    (hfg:∀ x:Momentum,g x=star (f x)) (e:ℝ) (he:0<e) (a:ℂ) (u v:S.resolution.smooth) :
    ⟪((a • (X.fields.smear i (actualScaleProfile e f)).act) u:H),(v:H)⟫_ℂ =
      ⟪(u:H),((star a • (X.fields.smear (X.fields.conjugate i) (actualScaleProfile e g)).act) v:H)⟫_ℂ := by
  have h := actualContinuumSmear_adjoint X i (actualScaleProfile e f) (actualScaleProfile e g)
    (actualScaleProfile_compact e he f hf) (actualScaleProfile_compact e he g hg) (fun x=>by
      rw [actualScaleProfile_apply e he f,actualScaleProfile_apply e he g,hfg]
      simp)
  rw [h]
  simp only [LinearMap.smul_apply,Submodule.coe_smul,inner_smul_left,inner_smul_right,
    (X.fields.smear i (actualScaleProfile e f)).formal]
  rfl

namespace ActualUltraPreHilbert
variable (U : Ultrafilter ℕ) (hU : (U:Filter ℕ)≤atTop)
variable (e : ℕ→ℝ) (hp : ∀ i,0<e i)
variable (i:ι) (f g:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (hg:HasCompactSupport (⇑g:Momentum→ℂ))
variable (hfg:∀ x:Momentum,g x=star (f x))
variable (hRf:tsupport f⊆closedBall 0 4) (hRg:tsupport g⊆closedBall 0 4)
variable (a : ℕ→ℂ)
def actualScaledReadF : ℕ→Module.End ℂ S.resolution.smooth :=
  fun n=>a n • (X.fields.smear i (actualScaleProfile (e n) f)).act
def actualScaledReadG : ℕ→Module.End ℂ S.resolution.smooth :=
  fun n=>star (a n) • (X.fields.smear (X.fields.conjugate i) (actualScaleProfile (e n) g)).act

variable (HF : OriginalRowModel S e hp (actualScaledReadF X e i f a))
variable (HG : OriginalRowModel S e hp (actualScaledReadG X e i g a))
variable (HFV : ∀ z:ℂ, OriginalRowModel S e hp (actualOriginalScaledVariation S (fun n=>(e n)⁻¹)
  (X.fields.susy.spin z) (X.fields.parity i) (actualScaledReadF X e i f a)))
variable (HGV : ∀ z:ℂ, OriginalRowModel S e hp (actualOriginalScaledVariation S (fun n=>(e n)⁻¹)
  (X.fields.susy.spin z) (X.fields.parity i) (actualScaledReadG X e i g a)))
variable (hW : ∀ n:ℕ,∀ x:Momentum,∀ z:ℂ,∀ q:Bool,∀ j:ι,∀ k:SpaceTest,
      HasCompactSupport (⇑k:Momentum→ℂ)→tsupport k⊆closedBall x (4*(e n)⁻¹)→X.fields.parity j=q →
      gradedDiff (X.fields.susy.spin z) (X.fields.smear j k).act q∈
        actualLocalLinearRow X.fields (closedBall x (4*(e n)⁻¹)) (!q))
variable (hPoint : ∀ m:ℕ,Tendsto (fun n=>‖star (a n) • physicalPoint
  (X.fields.form (X.fields.conjugate i)) (e n*m) 0 X.fields.vacuum‖) atTop (𝓝 0))

include hp hf hg hfg in
theorem actualScaledRead_formal (n:ℕ) (u v:S.resolution.smooth) :
    ⟪(actualScaledReadF X e i f a n u:H),(v:H)⟫_ℂ =
      ⟪(u:H),(actualScaledReadG X e i g a n v:H)⟫_ℂ :=
  actualScaledSmear_formal X i f g hf hg hfg (e n) (hp n) (a n) u v

include hU hf hg hfg hRf hRg HFV HGV hW hPoint in
theorem actualNativeEq15_scaledRead (m:ℕ) (t:ℝ) (ht:0<t) :
    let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
    let A:=(actualFieldGraph T.resolution.smooth
      (actualOriginalNativeField U S e hp (actualScaledReadF X e i f a) HF)
      (actualOriginalNativeField U S e hp (actualScaledReadG X e i g a) HG) T.resolution.dense
      (actualOriginalNativeField_formal U S e hp (actualScaledReadF X e i f a)
        (actualScaledReadG X e i g a) HF HG (actualScaledRead_formal X e hp i f g hf hg hfg a))).effect t
    ∃ C:ℝ,0≤C ∧ ∀ τ:ℝ,0<τ→∀ x,T.cut m x=x →
      (actualSpatialQuadratic T A (actualPositiveFrequencyMeasure τ) x).re≤C*Real.sqrt τ*‖x‖^2 := by
  let F:=actualScaledReadF X e i f a
  let G:=actualScaledReadG X e i g a
  have hFG := actualScaledRead_formal X e hp i f g hf hg hfg a
  have hRoster (n:ℕ) : ActualOriginalLocalRoster X (F n) (G n) (X.fields.parity i) (e n)⁻¹ :=
    actualScaledOriginalLocalRoster X i f g hf hg hRf hRg (e n) (hp n) (a n) (star (a n)) (hW n)
  exact actualNativeEq15_positive_sameSource U hU S X e hp F G HF HG hFG (X.fields.parity i)
    HFV HGV hRoster (X.fields.conjugate i) g hg (fun n=>star (a n)) (fun _=>rfl) hPoint
    (actualOriginalSquare_graph_fromRows S X e hp F G HG hFG) m t ht

#print axioms XuGap.actualScaledSmear_formal
#print axioms XuGap.ActualUltraPreHilbert.actualScaledRead_formal
#print axioms XuGap.ActualUltraPreHilbert.actualNativeEq15_scaledRead
end ActualUltraPreHilbert
end XuGap