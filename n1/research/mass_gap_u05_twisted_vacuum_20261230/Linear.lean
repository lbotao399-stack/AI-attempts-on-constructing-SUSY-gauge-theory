import TwistedVacuum.Algebra
import TwistedVacuum.Sandwich

/-! Finite changes of fermion basis that apply the same real matrix to both kinds of letters. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [Fintype Q]

def blend (z : Q → ℂ) (v : Q → A) : A := ∑ i, z i • v i

theorem blend_mul (z w : Q → ℂ) (v u : Q → A) : blend z v * blend w u =
    ∑ i, ∑ j, (z i * w j) • (v i * u j) := by
  rw [blend,blend,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc,mul_smul_comm,smul_smul]

theorem blend_anti (z w : Q → ℂ) (v u : Q → A) :
    blend z v * blend w u + blend w u * blend z v =
      ∑ i, ∑ j, (z i * w j) • (v i * u j + u j * v i) := by
  rw [blend_mul,blend_mul w z]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_add,mul_comm (w j)]

def rebase (F : Fermions Q A) (O : Mat Q) : Fermions Q A where
  creation i := blend (fun j => O j i) F.creation
  removal i := blend (fun j => O j i) F.removal
  vacuum := F.vacuum

theorem rebase_letter (F : Fermions Q A) (O : Mat Q) (p : Bool) (i : Q) :
    letter (rebase F O) (p,i) = blend (fun j => O j i) (fun j => letter F (p,j)) := by
  cases p <;> rfl

#print axioms TwistedVacuum.blend
#print axioms TwistedVacuum.blend_mul
#print axioms TwistedVacuum.blend_anti
#print axioms TwistedVacuum.rebase
#print axioms TwistedVacuum.rebase_letter

end TwistedVacuum
end
