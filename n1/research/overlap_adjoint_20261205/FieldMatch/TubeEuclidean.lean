import TubeCone

/-! # Real Euclidean slices of the centered two-field product -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



def tubePosition : FourMomentum →L[ℝ] Tube :=
  LinearMap.toContinuousLinearMap {
    toFun x := LinearMap.toContinuousLinearMap {
      toFun p := -((x.1 * p.1 : ℝ) : ℂ) + (⟪x.2,p.2⟫_ℝ : ℂ) * Complex.I
      map_add' := by
        intro p q
        simp only [Prod.fst_add,Prod.snd_add,inner_add_right]
        push_cast
        ring
      map_smul' := by
        intro c p
        simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,smul_eq_mul,
          RingHom.id_apply,Complex.real_smul]
        push_cast
        ring }
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro p
      simp only [LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,
        ContinuousLinearMap.add_apply,Prod.fst_add,Prod.snd_add,inner_add_left]
      push_cast
      ring
    map_smul' := by
      intro c x
      apply ContinuousLinearMap.ext
      intro p
      simp only [LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,
        ContinuousLinearMap.smul_apply,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,
        smul_eq_mul,RingHom.id_apply,Complex.real_smul]
      push_cast
      ring }

theorem tube_value (x p : FourMomentum) : tubePosition x p =
    -((x.1 * p.1 : ℝ) : ℂ) + (⟪x.2,p.2⟫_ℝ : ℂ) * Complex.I := rfl

theorem tube_real (x p : FourMomentum) :
    (tubePosition x p).re = -x.1 * p.1 := by
  simp [tube_value,Complex.mul_re]

theorem tube_position {u : FourMomentum} (hu : 0 < u.1) : tubeInside (tubePosition u) := by
  refine ⟨u.1,hu,?_⟩
  intro p hp
  rw [tube_norm hp,tube_real,zero_sub,neg_mul]

omit [CompleteSpace H] in
theorem tube_euclidean (J : JointSpectrum H) {u : FourMomentum} (hu : 0 < u.1) :
    tubeRead J (tubePosition u) = J.read (euclidean_wave u) := by
  apply J.congr (tube_position hu).bounded (euclidean_bounded u)
  intro p hp
  have h : 0 ≤ p.1 := (norm_nonneg _).trans hp
  rw [tubeSymbol,indicator_of_mem (show p ∈ tubeCone from hp),tube_value,Complex.exp_add]
  simp [euclidean_wave,translationWave,timePhase,abs_of_pos hu,max_eq_left h,Complex.ofReal_exp]

omit [CompleteSpace H] in
theorem tube_external (J : JointSpectrum H) {u : FourMomentum} (hu : 0 < u.1) (d : ℝ) :
    tubeEnd J d (tubePosition u) = J.read (external_wave u d) * J.cut d := by
  unfold JointSpectrum.cut
  rw [← J.mul (external_bounded _ _) (energySymbol_bounded _)]
  apply J.congr (tube_band_bounded _ _) ((external_bounded _ _).product (energySymbol_bounded _))
  intro p hp
  by_cases h : p.1 ≤ d
  · rw [tubeSymbol,indicator_of_mem (show p ∈ tubeBand d from ⟨hp,h⟩)]
    simp only [ContinuousLinearMap.smul_apply,tube_value,smul_eq_mul,energySymbol,if_pos h,
      external_wave,translationWave,timePhase,min_eq_right h,abs_of_pos hu,real_inner_smul_left,
      zero_mul,zero_add,mul_one,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp [tubeSymbol,tubeBand,indicator,energySymbol,h]

#print axioms XuGap.EnergyUnits.tube_value
#print axioms XuGap.EnergyUnits.tube_real
#print axioms XuGap.EnergyUnits.tube_position
#print axioms XuGap.EnergyUnits.tube_euclidean
#print axioms XuGap.EnergyUnits.tube_external

end EnergyUnits
end XuGap
