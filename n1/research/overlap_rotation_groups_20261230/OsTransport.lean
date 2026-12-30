import OsRatio
import OsSegment

/-!
# Normalized path transport and comparison of nearby paths
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {G K : Type} [Group G] [TopologicalSpace G] [Group K]
variable {f : G → K} {U : Set G}
variable [IsTopologicalGroup G] {x y z : G}

def development (D : Patch f U) (p : Path x y) : I → K :=
  Classical.choose (develop_exists D p.continuous)

theorem development_law (D : Patch f U) (p : Path x y) :
    Develops f p (development D p) :=
  Classical.choose_spec (develop_exists D p.continuous)

def transport (D : Patch f U) (p : Path x y) : K := development D p 1

theorem transport_const (D : Patch f U) (x : G) : transport D (Path.refl x) = 1 := by
  have h : Develops f (Path.refl x) (fun _ => 1) :=
    ⟨rfl, fun t => Eventually.of_forall fun u => by simp [patch_id D]⟩
  exact congrFun (developments_eq (development_law D _) h) 1

theorem transport_near (D : Patch f U) (p : Path x y) (q : Path x z)
    (close : ∀ t, (p t)⁻¹ * q t ∈ U) : transport D q = transport D p * f (y⁻¹ * z) := by
  let a := development D p
  let b := fun t => a t * f ((p t)⁻¹ * q t)
  have h : Develops f q b := by
    constructor
    · simp [b, a, (development_law D p).1, patch_id D]
    intro t
    filter_upwards [(development_law D p).2 t, near_increment D p.continuous t,
      near_increment D q.continuous t] with u au pu qu
    change development D p u * _ = development D p t * _ * _
    rw [au, mul_assoc, mul_assoc, patch_increment D _ _ _ pu (close u),
      patch_increment D _ _ _ (close t) qu]
  have e := congrFun (developments_eq (development_law D q) h) 1
  simpa only [transport, b, a, Path.target] using e

#print axioms OsReflection.development
#print axioms OsReflection.development_law
#print axioms OsReflection.transport
#print axioms OsReflection.transport_const
#print axioms OsReflection.transport_near
end OsReflection
