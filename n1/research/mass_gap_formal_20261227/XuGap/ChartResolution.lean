import XuGap.VacuumSymbol
import XuGap.ConeResolution

/-!
# The vacuum resolution follows from the Hilbert spectral coordinates
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum}

theorem spin_coordinates (u : WeylPair) :
    u 0 • spinUnit 0 + u 1 • spinUnit 1 = u := by
  ext i
  fin_cases i <;> simp [spinUnit,Pi.single_apply]

theorem spin_components (b : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] ℂ)
    (u z : WeylPair) :
    spinEval u (fun i => spinEval z (fun j => b (spinUnit i) (spinUnit j))) = b u z := by
  conv_rhs =>
    rw [← spin_coordinates u,← spin_coordinates z]
  simp only [spinEval,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

variable (C : MultipletChart Z F) (D : SpectralCoordinates J μ Y C.vacuumScope)

theorem MultipletChart.direction_amplitude (u z : WeylPair) (v : V) :
    ∀ᵐ k ∂μ, C.amplitude D k (F.rightHook.direction v u z) =
      (Complex.I * momentumPair k u z) • C.amplitude D k v := by
  have a := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => C.component_amplitude D i j v
  filter_upwards [a] with k h
  rw [← spin_components (momentumPair k) u z]
  simp only [HookFrame.direction,PointMultiplet.rightHook,spinColumn,LinearMap.coe_mk,
    AddHom.coe_mk,spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,h,
    smul_eq_mul]
  module

theorem MultipletChart.resolution :
    VacuumResolution F Z.jointInterior Z.fields.vacuum C.full μ (C.amplitude D) where
  total := J.vector_total
  cut _ he _ v := C.spectral_measure D he.le v
  deriv := C.direction_amplitude D

#print axioms XuGap.spin_coordinates
#print axioms XuGap.spin_components
#print axioms XuGap.MultipletChart.direction_amplitude
#print axioms XuGap.MultipletChart.resolution

end XuGap
