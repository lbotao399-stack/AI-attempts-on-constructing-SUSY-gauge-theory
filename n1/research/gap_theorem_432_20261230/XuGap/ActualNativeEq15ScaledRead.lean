import XuGap.ActualNativeEffectFromOriginalEq15
import XuGap.ActualOriginalSquareGraphFromRows
import XuGap.ActualPositiveFrequencyMeasure
import XuGap.ActualScaledOriginalLocalRoster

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

end ActualUltraPreHilbert

end XuGap
