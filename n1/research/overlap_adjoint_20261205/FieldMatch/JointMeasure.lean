import AxisMatch
import XuGap.SpectralCoordinates
import LocalBounds.Intrinsic

/-!
# One joint spectral measure and arbitrary bounded Borel readings

The sign of the physical motion is accounted for before using uniqueness
of the characteristic function. Polarize with both real and imaginary parts.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)

theorem wave_match (x : FourMomentum) : translationWave x = Spectral.phase x := by
  funext p
  unfold translationWave timePhase Spectral.phase
  rw [mul_one,mul_comm x.1 p.1]
  rfl

theorem vector_law (same : q.physical = Z.fields.susy) (v : H) :
    translationLaw m v (J.μ v) := by
  refine ⟨J.finite v,fun x => ?_⟩
  have a : coordinates (-(jointVector x)) = -merge x := by
    rw [map_neg]
    rfl
  rw [← a,translation_match q same,neg_neg]
  change ⟪v,J.U (splitPosition (jointVector x)) v⟫_ℂ = _
  rw [split_joint,JointSpectrum.U,J.measure (translationWave_bounded _),wave_match]

theorem same_measure (same : q.physical = Z.fields.susy) :
    physicalMeasure m = J.μ := by
  funext v
  have a := vector_law (P := P) q same v
  exact law_unique (Classical.epsilon_spec ⟨_,a⟩) a

theorem vector_unique (same : q.physical = Z.fields.susy) (v w : H)
    (h : ∀ x, ⟪v,J.move x v⟫_ℂ = ⟪w,J.move x w⟫_ℂ) : J.μ v = J.μ w := by
  have b : translationLaw m w (J.μ v) := by
    refine ⟨J.finite v,fun x => ?_⟩
    have k := (vector_law (P := P) q same v).2 x
    rw [← k]
    obtain ⟨y,hy⟩ := coordinates.surjective (-merge x)
    rw [← hy,translation_match q same]
    exact (h _).symm
  exact law_unique b (vector_law (P := P) q same w)

theorem spectral_orthogonal (same : q.physical = Z.fields.susy) (u w : H)
    (h : ∀ x, ⟪u,J.move x w⟫_ℂ = 0)
    {f : FourMomentum → ℂ} (hf : BoundedSymbol f) :
    ⟪u,J.read f w⟫_ℂ = 0 := by
  have e (z : ℂ) : J.μ (u+z • w) = J.μ (u-z • w) := by
    apply vector_unique (P := P) q same
    intro x
    have r : ⟪w,J.move x u⟫_ℂ = 0 := by
      rw [← inner_conj_symm,J.move_inner,h,map_zero]
    simp only [map_add,map_sub,map_smul,inner_add_left,inner_sub_left,inner_add_right,
      inner_sub_right,inner_smul_left,inner_smul_right,h,r,mul_zero,zero_add,add_zero,sub_zero]
    ring
  have a (z : ℂ) :
      z * ⟪u,J.read f w⟫_ℂ + conj z * ⟪w,J.read f u⟫_ℂ = 0 := by
    have b : ⟪u+z • w,J.read f (u+z • w)⟫_ℂ = ⟪u-z • w,J.read f (u-z • w)⟫_ℂ := by
      rw [J.measure hf,J.measure hf,e z]
    simp only [map_add,map_sub,map_smul,inner_add_left,inner_sub_left,inner_add_right,
      inner_sub_right,inner_smul_left,inner_smul_right] at b
    linear_combination b / 2
  have c := a 1
  have d := a Complex.I
  rw [map_one,one_mul,one_mul] at c
  rw [Complex.conj_I,neg_mul,← sub_eq_add_neg,← mul_sub, mul_eq_zero] at d
  have b := sub_eq_zero.mp (d.resolve_left Complex.I_ne_zero)
  rw [← b,← two_mul] at c
  exact (mul_eq_zero.mp c).resolve_left two_ne_zero

#print axioms XuGap.EnergyUnits.wave_match
#print axioms XuGap.EnergyUnits.vector_law
#print axioms XuGap.EnergyUnits.same_measure
#print axioms XuGap.EnergyUnits.vector_unique
#print axioms XuGap.EnergyUnits.spectral_orthogonal
end EnergyUnits
end XuGap
