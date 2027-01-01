import TargetFree.Connected

/-! A moving choice of thirty columns suffices. Neither the inverse norm nor even
invertibility of the change of coordinates is an extra premise. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def responses (Q : V →ₗ[ℂ] (Labels → ℂ)) (u : Labels → V) : Matrix Labels Labels ℂ :=
  Matrix.of fun i j => Q (u j) i

def change (u : Labels → V) (A : Matrix Labels Labels ℂ) (j : Labels) : V :=
  ∑ k, A k j • u k

theorem responses_mul (Q : V →ₗ[ℂ] (Labels → ℂ)) (u : Labels → V)
    (A : Matrix Labels Labels ℂ) :
    responses Q (change u A) = responses Q u * A := by
  ext i j
  simp only [responses,of_apply,change,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem old_columns {Q : V →ₗ[ℂ] (Labels → ℂ)} {u : Labels → V}
    {A : Matrix Labels Labels ℂ} (hu : IsUnit (responses Q (change u A))) :
    LinearIndependent ℂ u ∧ IsUnit A := by
  rw [responses_mul,IsUnit.mul_iff] at hu
  exact ⟨LinearIndependent.of_comp Q
    (Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_of_isUnit hu.1)),hu.2⟩

theorem full_rank {Q : V →ₗ[ℂ] (Labels → ℂ)} {u : Labels → V}
    {A : Matrix Labels Labels ℂ} {D : Matrix Labels Labels ℂ}
    (hd : IsUnit D)
    (eq : ∀ i j, D i j = Q (change u A j) i) :
    LinearIndependent ℂ u := by
  have h : D = responses Q (change u A) := Matrix.ext eq
  rw [h] at hd
  exact (old_columns hd).1

theorem arbitrary_scalar {Q : V →ₗ[ℂ] (Labels → ℂ)} {u : Labels → V}
    {A : Matrix Labels Labels ℂ} {z : Labels → V} (hz : ∀ j, Q (z j) = 0)
    (hu : IsUnit (responses Q fun j => change u A j + z j)) :
    LinearIndependent ℂ u ∧ IsUnit A := by
  have h : responses Q (fun j => change u A j + z j) = responses Q (change u A) := by
    ext i j
    simp only [responses,of_apply,map_add,hz,add_zero]
  rw [h] at hu
  exact old_columns hu

end
end TargetFree

#print axioms TargetFree.responses
#print axioms TargetFree.change
#print axioms TargetFree.responses_mul
#print axioms TargetFree.old_columns
#print axioms TargetFree.full_rank
#print axioms TargetFree.arbitrary_scalar
