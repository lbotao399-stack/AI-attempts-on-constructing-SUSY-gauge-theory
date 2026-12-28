import XuGap.ActualLocalRadiusScaling
import XuGap.ActualOriginalShiftRows
import XuGap.ActualNativeEq15ScaledRead
import XuGap.ActualWardLocalityScaledRoster

noncomputable section
open Set Metric
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)
  (e : ℕ → ℝ) (hp : ∀ n,0<e n)
variable (i : ι) (f g : SpaceTest) (a : ℕ→ℂ) (r:ℝ)
  (hf : HasCompactSupport (⇑f:Momentum→ℂ)) (hg : HasCompactSupport (⇑g:Momentum→ℂ))
  (hRf : tsupport f⊆closedBall 0 r) (hRg : tsupport g⊆closedBall 0 r)
variable (w : WardLocality X.fields)

include hp hf hg hRf hRg in
theorem actualScaledShiftRows_local (x : Momentum) (n : ℕ) :
    let t := fun n => (e n)⁻¹ • x
    let O := closedBall ((e n)⁻¹ • x) ((e n)⁻¹*r)
    actualShiftRows S (actualScaledReadF X e i f a) t n ∈ actualLocalLinearRow X.fields O (X.fields.parity i) ∧
    actualShiftRows S (actualScaledReadG X e i g a) t n ∈ actualLocalLinearRow X.fields O (X.fields.parity i) := by
  refine ⟨?_,?_⟩
  · exact actualScaledSmear_localRow_radius X i f hf r hRf (e n) (hp n) (a n) _
  · rw [←X.fields.same i]
    exact actualScaledSmear_localRow_radius X (X.fields.conjugate i) g hg r hRg (e n) (hp n) (star (a n)) _

include hp hf hg hRf hRg w in
theorem actualScaledShiftRows_locality (x y : Momentum) (hxy : apart (closedBall y r) (closedBall x r))
    (n : ℕ) :
    let Fy := actualShiftRows S (actualScaledReadF X e i f a) (fun n=>(e n)⁻¹ • y)
    let Fx := actualShiftRows S (actualScaledReadF X e i f a) (fun n=>(e n)⁻¹ • x)
    let Gx := actualShiftRows S (actualScaledReadG X e i g a) (fun n=>(e n)⁻¹ • x)
    let p := X.fields.parity i
    Fy n * Fx n = actualParitySign p p • (Fx n * Fy n) ∧
    Fy n * Gx n = actualParitySign p p • (Gx n * Fy n) ∧
    ∀ z : ℂ, Commute
      (actualOriginalScaledVariation S (fun n=>(e n)⁻¹) (X.fields.susy.spin z) p Fy n) (Fx n) ∧
      Commute (actualOriginalScaledVariation S (fun n=>(e n)⁻¹) (X.fields.susy.spin z) p Fy n) (Gx n) := by
  let p:=X.fields.parity i
  let O:=closedBall ((e n)⁻¹ • y) ((e n)⁻¹*r)
  let V:=closedBall ((e n)⁻¹ • x) ((e n)⁻¹*r)
  have hap:=actualApart_scaled_balls hxy (e n)⁻¹ (inv_pos.mpr (hp n))
  obtain ⟨hFy,_⟩:=actualScaledShiftRows_local X e hp i f g a r hf hg hRf hRg y n
  obtain ⟨hFx,hGx⟩:=actualScaledShiftRows_local X e hp i f g a r hf hg hRf hRg x n
  refine ⟨actualLocalLinearRow_pair X.fields hap p p hFy hFx,
    actualLocalLinearRow_pair X.fields hap p p hFy hGx,fun z=>?_⟩
  let Fy:=actualShiftRows S (actualScaledReadF X e i f a) (fun n=>(e n)⁻¹ • y)
  let B:=actualOriginalScaledVariation S (fun n=>(e n)⁻¹) (X.fields.susy.spin z) p Fy n
  have hV : B∈actualLocalLinearRow X.fields O (!p) := by
    unfold B actualOriginalScaledVariation
    exact Submodule.smul_mem _ _ (actualLocalWard_span X.fields O (X.fields.susy.spin z) p
      (actualWardLocality_localLinear X.fields w z O p) hFy)
  have hsign:actualParitySign (!p) p=1:=by cases p <;> rfl
  exact ⟨by
    have h:=actualLocalLinearRow_pair X.fields hap (!p) p hV hFx
    rw [hsign,one_smul] at h
    exact h,by
    have h:=actualLocalLinearRow_pair X.fields hap (!p) p hV hGx
    rw [hsign,one_smul] at h
    exact h⟩

#print axioms XuGap.ActualUltraPreHilbert.actualScaledShiftRows_local
#print axioms XuGap.ActualUltraPreHilbert.actualScaledShiftRows_locality
end ActualUltraPreHilbert
end XuGap
