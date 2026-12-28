import XuGap.ActualTransverseUniformFamily
import XuGap.ActualRefinedPairVacuum
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 {E:ℝ} (he:0<E)
variable {D:Type*} [AddCommGroup D] [Module ℂ D] {EP:EnergyPieces D H}
  {T:VacuumTranslations H}
omit [CompleteSpace H] in
theorem actualCrop_moving_zero (a b c d:ℝ) (Z:H→L[ℂ] H):
    S.moving (S.read (actualTransverseCropSymbol E he.le a b c d)*Z*S.read (actualTransverseCropSymbol E he.le a b c d)) E 1 0=
      S.read (actualTransverseCropSymbol E he.le a b c d)*Z*S.read (actualTransverseCropSymbol E he.le a b c d):=by
  rw [JointSpectrum.moving,smul_zero,S.transport_zero]
  unfold compressed
  let P:=S.read (actualTransverseCropSymbol E he.le a b c d)
  change S.cut E*(P*Z*P)*S.cut E=P*Z*P
  have h:S.cut E*P=P:=actualTransverseCrop_inside S E he.le a b c d
  have h':P*S.cut E=P:=by
    exact (S.cut_comm (actualTransverseCrop_bounded E he.le a b c d) E).eq.trans h
  calc
    _ = (S.cut E*P)*Z*(P*S.cut E):=by noncomm_ring
    _ = _ :=by rw [h,h']

theorem actualTransverse_uniform_pair (K:ℂ→ℝ) (hK:∀ z,0≤K z):
    ∃ C:ℝ,0≤C∧∀ a b c d {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ∀ (F₁ F₂:PointForm EP) (Z₁ Z₂:H→L[ℂ] H),
        CenteredBand T F₁ (S.moving Z₁ E 1)→CenteredBand T F₂ (S.moving Z₂ E 1)→
        (∀ (Z:H→L[ℂ] H),Z=Z₁∨Z=Z₂→
          ∀ z (w:Fin 3→ℝ),(∀ i,0<w i)→∀ x:Momentum,
            ‖∫ y,boxKernel spatialKernel w 0 y • bandAct
              (X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))) false
              (S.moving Z E 1 (x+spaceVector y))‖≤K z*√(w 0*w 1*w 2))→
        ‖S.read (actualTransverseCropSymbol E he.le a b c d)*(Z₁+Complex.I • Z₂)*
          S.read (actualTransverseCropSymbol E he.le a b c d)‖≤C*√δ:=by
  obtain ⟨C,hC,h⟩:=actualTransverse_centered_uniformFamily (EP:=EP) (T:=T) X he K hK
  refine ⟨2*C,by positivity,fun a b c d δ hd hab hcd F₁ F₂ Z₁ Z₂ h₁ h₂ hBound=>?_⟩
  let P:=S.read (actualTransverseCropSymbol E he.le a b c d)
  have h₁':‖P*Z₁*P‖≤C*√δ:=by
    simpa only [actualCrop_moving_zero he] using (h a b c d hd hab hcd F₁ Z₁ h₁ (hBound Z₁ (Or.inl rfl)))
  have h₂':‖P*Z₂*P‖≤C*√δ:=by
    simpa only [actualCrop_moving_zero he] using (h a b c d hd hab hcd F₂ Z₂ h₂ (hBound Z₂ (Or.inr rfl)))
  change ‖P*(Z₁+Complex.I • Z₂)*P‖≤_
  rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  exact (norm_add_le _ _).trans (by
    have hI:‖Complex.I • (P*Z₂*P)‖≤C*√δ:=(norm_smul_le Complex.I (P*Z₂*P)).trans (by rw [Complex.norm_I,one_mul];exact h₂')
    linarith)

#print axioms XuGap.actualCrop_moving_zero
#print axioms XuGap.actualTransverse_uniform_pair
end XuGap
