import XuGap.ConeDerivative

/-!
# Vacuum derivatives for the two Pauli orientations with separate exceptional sets
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    {G : Superalgebra D} {F : PointMultiplet G V τ}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum} [SigmaFinite μ] {L : Momentum → V →ₗ[ℂ] Y}
    {R : Type} [Group R] [MeasurableSpace R] [MeasurableMul₂ R] [MeasurableInv R]
    {a : SpectralOrbit R μ (axialWeight (fun k => F.axialForm (L k)))}
    (b : SpinCover a) (η : Measure R) [SFinite η] [η.IsMulLeftInvariant] [NeZero η]
    (d : ∀ u z v, ∀ᵐ k ∂μ, L k (F.rightHook.direction v u z) =
      (Complex.I * momentumPair k u z) • L k v)

include b η d in
theorem SpinCover.derivative_curls (z : WeylPair) :
    ∀ᵐ k ∂μ, massPolynomial k = 0 →
      L k (F.rightHook.axialCurl z) = 0 ∧ L k (F.leftHook.axialCurl z) = 0 := by
  filter_upwards [b.curls η,
    F.axial_directions d 0 z (F.rightHook.j 1 z),
    F.axial_directions d 1 z (F.rightHook.j 0 z),
    F.axial_directions d 0 z (F.leftHook.j 1 z),
    F.axial_directions d 1 z (F.leftHook.j 0 z)] with k hk e f g h
  intro hm
  obtain ⟨q,r⟩ := hk hm z
  constructor
  · rw [HookFrame.axialCurl,map_sub,e.1,f.1,(F.axial_slots (L k) 1 z).1,
      (F.axial_slots (L k) 0 z).1,mul_smul,mul_smul,← smul_sub,q,smul_zero]
  rw [HookFrame.axialCurl,map_sub,g.2,h.2,(F.axial_slots (L k) 1 z).2,
    (F.axial_slots (L k) 0 z).2,mul_smul,mul_smul,← smul_sub,r,smul_zero]

open scoped ENNReal

omit [InnerProductSpace ℂ Y] [SigmaFinite μ] in
theorem density_null {W : Momentum → Y}
    (hw : ∀ᵐ k ∂μ, massPolynomial k = 0 → W k = 0) :
    spectralDensity μ (fun k => ‖W k‖^2) {k | massPolynomial k = 0} = 0 := by
  rw [spectralDensity,withDensity_apply _
    (measurableSet_eq_fun massPolynomial_cont.measurable measurable_const)]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero_fun
  have h := ae_restrict_mem (μ := μ)
    (measurableSet_eq_fun massPolynomial_cont.measurable (measurable_const (a := (0:ℝ))))
  filter_upwards [h,ae_restrict_of_ae hw] with k hk hv
  simp [hv hk]

#print axioms XuGap.SpinCover.derivative_curls
#print axioms XuGap.density_null

end XuGap
