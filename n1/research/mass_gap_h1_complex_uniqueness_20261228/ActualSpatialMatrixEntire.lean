import XuGap.ActualComplexBand
noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace XuGap
def actualConeComponent (j : Fin 4) (p : FourMomentum) : ℝ :=
  if ‖p.2‖≤p.1 then component j p else 0

theorem actualConeComponent_measurable (j : Fin 4) : Measurable (actualConeComponent j) :=
  Measurable.ite (measurableSet_le measurable_snd.norm measurable_fst) (component_continuous j).measurable measurable_const

theorem actualConeComponent_bound (j : Fin 4) {E : ℝ} (he : 0≤E) (p : FourMomentum) (hp : p.1≤E) :
    ‖actualConeComponent j p‖≤E := by
  unfold actualConeComponent
  split
  next h => exact (component_future j p h).trans hp
  next h => simpa using he

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : JointSpectrum H)
def actualCoordinateBandWave (j : Fin 4) (E : ℝ) (z : ℂ) := T.read (actualComplexBandSymbol E (actualConeComponent j) z)
theorem actualCoordinateBandWave_entire (j : Fin 4) (E : ℝ) (he : 0≤E) :
    Differentiable ℂ (actualCoordinateBandWave T j E) :=
  actualComplexBand_entire T E _ E (actualConeComponent_measurable j) (actualConeComponent_bound j he) he

theorem actualCoordinateBandWave_real (j : Fin 4) (E : ℝ) (he : 0≤E) (s : ℝ) :
    actualCoordinateBandWave T j E (s:ℂ)=T.U (s • coordinateAxis j)*T.cut E := by
  unfold actualCoordinateBandWave JointSpectrum.U JointSpectrum.cut
  rw [← T.mul (translationWave_bounded _) (energySymbol_bounded E)]
  apply T.congr (actualComplexBandSymbol_bounded E _ E (actualConeComponent_measurable j)
    (actualConeComponent_bound j he) he _) ((translationWave_bounded _).product (energySymbol_bounded E))
  intro p hp
  simp only [actualComplexBandSymbol,actualConeComponent,if_pos hp,axis_wave,timePhase]
  congr 1
  push_cast
  ring_nf

def actualSpatialAnalyticMatrix (j : Fin 4) (E R : ℝ) (B : H →L[ℂ] H) (x y : H) (z : ℂ) :=
  ⟪y,actualCoordinateBandWave T j R z (B (actualCoordinateBandWave T j E (-z) x))⟫_ℂ

theorem actualSpatialAnalyticMatrix_entire (j : Fin 4) (E R : ℝ) (he : 0≤E) (hr : 0≤R)
    (B : H →L[ℂ] H) (x y : H) :
    Differentiable ℂ (actualSpatialAnalyticMatrix T j E R B x y) := by
  have hB : Differentiable ℂ (fun z : ℂ => B (actualCoordinateBandWave T j E (-z) x)) :=
    B.differentiable.comp (((actualCoordinateBandWave_entire T j E he).comp differentiable_neg).clm_apply (differentiable_const x))
  exact (innerSL ℂ y).differentiable.comp ((actualCoordinateBandWave_entire T j R hr).clm_apply hB)

theorem actualSpatialAnalyticMatrix_real (j : Fin 4) (E R : ℝ) (he : 0≤E) (hr : 0≤R)
    (B : H →L[ℂ] H) (x y : H) (hx : T.cut E x=x)
    (hTransfer : ∀ v : H, T.cut R (B (T.cut E v))=B (T.cut E v)) (s : ℝ) :
    actualSpatialAnalyticMatrix T j E R B x y (s:ℂ) =
      ⟪y,T.U (s • coordinateAxis j) (B (T.U ((-s) • coordinateAxis j) x))⟫_ℂ := by
  unfold actualSpatialAnalyticMatrix
  rw [actualCoordinateBandWave_real T j R hr,
    show -(s:ℂ)=((-s:ℝ):ℂ) by push_cast; rfl,actualCoordinateBandWave_real T j E he]
  simp only [ContinuousLinearMap.mul_apply,hx]
  have hInput : T.cut E (T.U ((-s) • coordinateAxis j) x)=T.U ((-s) • coordinateAxis j) x := by
    rw [← ContinuousLinearMap.mul_apply,(T.U_cut _ _).symm.eq,ContinuousLinearMap.mul_apply,hx]
  rw [← hInput,hTransfer,hInput]
#print axioms XuGap.actualConeComponent_measurable
#print axioms XuGap.actualConeComponent_bound
#print axioms XuGap.actualCoordinateBandWave_entire
#print axioms XuGap.actualCoordinateBandWave_real
#print axioms XuGap.actualSpatialAnalyticMatrix_entire
#print axioms XuGap.actualSpatialAnalyticMatrix_real
end XuGap
