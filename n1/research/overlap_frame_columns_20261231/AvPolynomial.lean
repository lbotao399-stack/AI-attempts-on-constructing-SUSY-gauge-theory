import AvFinite

/-!
# Polynomial dependence of conjugation on a finite-dimensional representation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def insertAt (l : Module.Dual ℂ V) : W →ₗ[ℂ] (V →ₗ[ℂ] W) where
  toFun w := l.smulRight w
  map_add' a b := by ext x; simp [smul_add]
  map_smul' a b := by
    ext x
    change l x • (a • b) = a • (l x • b)
    exact smul_comm _ _ _

theorem pol_map [Module.Finite ℂ V] (F : GroupPair → V →ₗ[ℂ] W)
    (p : ∀ x (l : Module.Dual ℂ W), Pol fun g => l (F g x))
    (l : Module.Dual ℂ (V →ₗ[ℂ] W)) : Pol fun g => l (F g) := by
  let b := Module.finBasis ℂ V
  have e (g) : F g = ∑ i, insertAt (b.coord i) (F g (b i)) := by
    ext x
    rw [LinearMap.sum_apply]
    have h := congrArg (F g) (b.sum_repr x)
    simp only [map_sum,map_smul] at h
    exact h.symm
  have w : (fun g => l (F g)) =
      fun g => ∑ i, (l.comp (insertAt (b.coord i))) (F g (b i)) := by
    funext g
    conv => lhs; rw [e,map_sum]
    rfl
  rw [w]
  exact Pol.sum _ (fun i => p (b i) _)

def conjugation (ρ : GroupPair →* Module.End ℂ V) (g : GroupPair) :
    Module.End ℂ (Module.End ℂ V) where
  toFun L := (ρ g⁻¹).comp (L.comp (ρ g))
  map_add' A B := by ext x; simp
  map_smul' a A := by ext x; simp

def Regular (ρ : GroupPair →* Module.End ℂ V) : Prop :=
  ∀ x (l : Module.Dual ℂ V), Pol fun g => l (ρ g x)

theorem pol_conjugation [Module.Finite ℂ V] {ρ : GroupPair →* Module.End ℂ V}
    (h : Regular ρ) (l : Module.Dual ℂ (Module.End ℂ (Module.End ℂ V))) :
    Pol fun g => l (conjugation ρ g) := by
  apply pol_map
  intro L
  apply pol_map
  intro x f
  let b := Module.finBasis ℂ V
  have e : (fun g => f (conjugation ρ g L x)) =
      fun g => ∑ i, b.coord i (ρ g x) * f (ρ g⁻¹ (L (b i))) := by
    funext g
    change f (ρ g⁻¹ (L (ρ g x))) = _
    have a := congrArg (fun z => f (ρ g⁻¹ (L z))) (b.sum_repr (ρ g x))
    simp only [map_sum,map_smul,smul_eq_mul] at a
    exact a.symm
  rw [e]
  exact Pol.sum _ (fun i => (h x (b.coord i)).mul (h (L (b i)) f).inv)

#print axioms FrameRotation.insertAt
#print axioms FrameRotation.pol_map
#print axioms FrameRotation.conjugation
#print axioms FrameRotation.Regular
#print axioms FrameRotation.pol_conjugation
end FrameRotation
