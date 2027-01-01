import TargetWardExponential.Quadratic

/-! The mixing of all subwords of a positive family is invertible with the opposite numerical contact. The proof tests the matrix on arbitrary full tables. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {R D s t a b : Finset J} {θ : J ↪ J} {u F Z : Table J}
def vector (R : Finset J) (Z : Table J) (a : Family R) := Z a.val

theorem vector_onto (R : Finset J) : Function.Surjective (vector R) := by
  intro v
  refine ⟨fun s => if h : s ∈ R.powerset then v ⟨s,h⟩ else 0,?_⟩
  funext a
  simp only [vector,dif_pos a.property]

theorem act_vector (R : Finset J) (F Z : Table J) :
    Matrix.vecMul (vector R Z) (triangular p R F) = vector R (conv p F Z) := by
  funext s
  change (∑ c : Family R, Z c.val * coefficient p F s.val c.val) = conv p F Z s.val
  rw [Finset.sum_coe_sort R.powerset (fun c => Z c * coefficient p F s.val c),
    collect_left p F (mem_powerset.mp s.property) (fun c l => Z c * l) (by simp),conv]
  exact sum_congr rfl fun a _ => mul_comm _ _

theorem triangular_inverse [Fintype J] (R : Finset J) (z : u ∅ = 0) (hu : Pure p u) :
    triangular p R (expTable p (-u)) * triangular p R (expTable p u) = 1 := by
  apply Matrix.vecMul_injective
  funext v
  obtain ⟨Z,rfl⟩ := vector_onto R v
  change Matrix.vecMul (vector R Z) _ = Matrix.vecMul (vector R Z) 1
  rw [← Matrix.vecMul_vecMul,act_vector,act_vector,Matrix.vecMul_one,
    ← conv_assoc,conv_swap p _ _ (exp_even p (even_neg p hu)),undo p z hu,unit_conv]

theorem kernel_vec [Fintype J] (w : Mirror p θ R) (hu : Pure p u)
    (z : u ∅ = 0) (q : Separate (R.map θ) u) (r : Reflected θ R u)
    (Z : Table J) (x : Family R → ℂ) :
    (kernel θ R (changeBy p u Z)).mulVec x = 0 ↔
    (kernel θ R Z).mulVec ((triangular p R (expTable p (-u))).mulVec x) = 0 := by
  have g := congrArg Matrix.conjTranspose (triangular_inverse p R z hu)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] at g
  have i := Matrix.mulVec_injective_iff_isUnit.mpr (IsUnit.of_mul_eq_one_right _ g)
  rw [quadratic p w hu z q r,Matrix.mul_assoc,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  exact ⟨fun h => i (h.trans (Matrix.mulVec_zero _).symm),fun h => by rw [h,Matrix.mulVec_zero]⟩

theorem kernel_rank [Fintype J] (w : Mirror p θ R) (hu : Pure p u)
    (z : u ∅ = 0) (q : Separate (R.map θ) u) (r : Reflected θ R u) (Z : Table J) :
    (kernel θ R (changeBy p u Z)).rank = (kernel θ R Z).rank := by
  apply le_antisymm
  · rw [quadratic p w hu z q r]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have v := quadratic p w (even_neg p hu) (by simp [z])
    (fun t l => by simp [q t l]) (mirror_negative r) (changeBy p u Z)
  rw [restored p Z z hu] at v
  rw [v]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end
end TargetWardExponential

#print axioms TargetWardExponential.vector
#print axioms TargetWardExponential.vector_onto
#print axioms TargetWardExponential.act_vector
#print axioms TargetWardExponential.triangular_inverse
#print axioms TargetWardExponential.kernel_vec
#print axioms TargetWardExponential.kernel_rank
