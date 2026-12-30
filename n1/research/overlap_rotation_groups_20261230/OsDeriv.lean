import OsGeneratorClaim

/-!
# Differentiability and linearity of the infinitesimal action on smooth vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open scoped ContDiff
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {V : ℝ → H ≃ₗᵢ[ℂ] H} {f : ℝ → ℂ}

theorem orbit_deriv (x : regularVectors V) :
    HasDerivAt (fun t => V t (x : H)) (deriv (fun t => V t (x : H)) 0) 0 := by
  have s : ContDiff ℝ ∞ (fun t => V t (x : H)) := x.property
  exact ((contDiff_infty_iff_deriv.mp s).1 0).hasDerivAt

def velocity (V : ℝ → H ≃ₗᵢ[ℂ] H) : regularVectors V →ₗ[ℂ] H where
  toFun v := deriv (fun t => V t (v : H)) 0
  map_add' := by
    intro u v
    have p := (orbit_deriv u).add (orbit_deriv v)
    simpa only [Submodule.coe_add,map_add] using p.deriv
  map_smul' := by
    intro c v
    have p := (orbit_deriv v).const_smul c
    simpa only [Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply] using p.deriv

#print axioms OsReflection.orbit_deriv
#print axioms OsReflection.velocity
end OsReflection
