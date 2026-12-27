import XuGap.ConeAxial

/-!
# The two curls before applying any supercharge
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    {G : Superalgebra D} (F : PointMultiplet G V τ)

def HookFrame.axialCurl (R : HookFrame V) (z : WeylPair) :=
  R.p 0 z (R.j 1 z) - R.p 1 z (R.j 0 z)

theorem HookFrame.current_eq (R : HookFrame V)
    (h : ∀ i j k v, R.bar i (R.d j k v) = R.d j k (R.bar i v)) (z : WeylPair) :
    R.currentCurl z = R.q z (R.axialCurl z) := by
  simp only [HookFrame.currentCurl,HookFrame.axialCurl,HookFrame.q,HookFrame.p,
    spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_sub,map_add,map_smul,h]
  module

theorem PointMultiplet.current_eq (z : WeylPair) :
    F.rightHook.currentCurl z = F.rightHook.q z (F.rightHook.axialCurl z) ∧
    F.leftHook.currentCurl z = F.leftHook.q z (F.leftHook.axialCurl z) := by
  constructor
  · exact F.rightHook.current_eq (fun i j k v => F.leftHook.commute i k j v) z
  exact F.leftHook.current_eq (fun i j k v => F.rightHook.commute i k j v) z

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

def PointMultiplet.axialForm (L : V →ₗ[ℂ] Y) :
    WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] Y :=
  spinColumn (fun i => spinColumn (fun j => L (F.J i j)))

theorem PointMultiplet.axial_slots (L : V →ₗ[ℂ] Y) (i : Fin 2) (z : WeylPair) :
    L (F.rightHook.j i z) = F.axialForm L (spinUnit i) z ∧
    L (F.leftHook.j i z) = F.axialForm L z (spinUnit i) := by
  unfold axialForm
  rw [spinColumn_unit]
  change _ ∧ _ = (z 0 • spinColumn (fun j => L (F.J 0 j)) +
    z 1 • spinColumn (fun j => L (F.J 1 j))) (spinUnit i)
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    spinColumn_unit,spinColumn_unit]
  simp [HookFrame.j,spinEval,PointMultiplet.rightHook,PointMultiplet.leftHook,spinColumn]

theorem PointMultiplet.axial_directions {L : Momentum → V →ₗ[ℂ] Y} {μ : Measure Momentum}
    (d : ∀ u z v, ∀ᵐ k ∂μ, L k (F.rightHook.direction v u z) =
      (Complex.I * momentumPair k u z) • L k v)
    (i : Fin 2) (z : WeylPair) (v : V) :
    ∀ᵐ k ∂μ,
      L k (F.rightHook.p i z v) = (Complex.I * momentumPair k (spinUnit i) z) • L k v ∧
      L k (F.leftHook.p i z v) = (Complex.I * momentumPair k z (spinUnit i)) • L k v := by
  filter_upwards [d (spinUnit i) z v,d z (spinUnit i) v] with k h g
  rw [← F.rightHook.direction_unit,← F.leftHook.direction_unit,F.swap_direction]
  exact ⟨h,g⟩

#print axioms XuGap.HookFrame.current_eq
#print axioms XuGap.PointMultiplet.current_eq
#print axioms XuGap.PointMultiplet.axial_slots
#print axioms XuGap.PointMultiplet.axial_directions

end XuGap
