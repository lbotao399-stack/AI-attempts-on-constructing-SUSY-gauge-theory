import XuGap.ActualTransverseUniformPair
import XuGap.ActualTransverseNoConstant
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 {E:ℝ} (he:0<E)
theorem actualTransverse_uniform_pairNoConstant (K:ℂ→ℝ) (hK:∀ z,0≤K z):
    ∃ C:ℝ,0≤C∧∀ a b c d {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ∀ (Z₁ Z₂:H→L[ℂ] H),
        (∀ (g:𝓢(Momentum,ℂ)) (τ:ℝ),0<τ→∀ u v:H,
          ExcludesConstant (fun x=>⟪u,shellRead g τ (fun y=>S.moving Z₁ E 1 (x+y)) v⟫_ℂ))→
        (∀ (g:𝓢(Momentum,ℂ)) (τ:ℝ),0<τ→∀ u v:H,
          ExcludesConstant (fun x=>⟪u,shellRead g τ (fun y=>S.moving Z₂ E 1 (x+y)) v⟫_ℂ))→
        (∀ (Z:H→L[ℂ] H),Z=Z₁∨Z=Z₂→
          ∀ z (w:Fin 3→ℝ),(∀ i,0<w i)→∀ x:Momentum,
            ‖∫ y,boxKernel spatialKernel w 0 y • bandAct
              (X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))) false
              (S.moving Z E 1 (x+spaceVector y))‖≤K z*√(w 0*w 1*w 2))→
        ‖S.read (actualTransverseCropSymbol E he.le a b c d)*(Z₁+Complex.I • Z₂)*
          S.read (actualTransverseCropSymbol E he.le a b c d)‖≤C*√δ:=by
  obtain ⟨C,hC,h⟩:=actualTransverse_centered_fromNoConstant X he K hK
  refine ⟨2*C,by positivity,fun a b c d δ hd hab hcd Z₁ Z₂ h₁ h₂ hBound=>?_⟩
  let P:=S.read (actualTransverseCropSymbol E he.le a b c d)
  have h₁':‖P*Z₁*P‖≤C*√δ:=by
    simpa only [actualCrop_moving_zero he] using (h a b c d hd hab hcd Z₁ h₁ (hBound Z₁ (Or.inl rfl)))
  have h₂':‖P*Z₂*P‖≤C*√δ:=by
    simpa only [actualCrop_moving_zero he] using (h a b c d hd hab hcd Z₂ h₂ (hBound Z₂ (Or.inr rfl)))
  change ‖P*(Z₁+Complex.I • Z₂)*P‖≤_
  rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  exact (norm_add_le _ _).trans (by
    have hI:‖Complex.I • (P*Z₂*P)‖≤C*√δ:=(norm_smul_le Complex.I (P*Z₂*P)).trans (by rw [Complex.norm_I,one_mul];exact h₂')
    linarith)

#print axioms XuGap.actualTransverse_uniform_pairNoConstant
end XuGap
