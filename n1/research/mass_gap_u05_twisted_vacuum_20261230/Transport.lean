import TwistedVacuum.Linear

/-! A real orthogonal change respecting the occupied subspace leaves the filled laws intact. -/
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
variable [DecidableEq Q] {F : Fermions Q A} {r : Q → Bool} {O : Mat Q}

theorem contraction_orthogonal (h : Oᵀ * O = 1) (p q : Bool) (i j : Q) :
    (∑ k, ∑ l, O k i * O l j * contraction (p,k) (q,l)) = contraction (p,i) (q,j) := by
  by_cases e : p = q
  · simp [contraction,e]
  · have t : (∑ k, O k i * O k j) = if i = j then 1 else 0 := by
      simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using
        congrFun (congrFun h i) j
    simp [contraction,e,mul_ite,t]

theorem rebase_car (hf : Filled F r) (h : Oᵀ * O = 1) (u v : Letter Q) :
    letter (rebase F O) u * letter (rebase F O) v +
      letter (rebase F O) v * letter (rebase F O) u = contraction u v • (1:A) := by
  rcases u with ⟨p,i⟩
  rcases v with ⟨q,j⟩
  rw [rebase_letter,rebase_letter,blend_anti]
  simp only [hf.car,smul_smul,← Finset.sum_smul,contraction_orthogonal h]

theorem rebase_filled (hf : Filled F r) (h : Oᵀ * O = 1)
    (block : ∀ i j, O i j ≠ 0 → r i = r j) :
    Filled (rebase F O) r := by
  refine ⟨hf.normalized,rebase_car hf h,?_,?_⟩
  · rintro ⟨p,i⟩ hp X
    rw [rebase_letter,blend]
    change F.vacuum _ = _
    simp only [Finset.sum_mul,map_sum,smul_mul_assoc,map_smul]
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : O j i = 0
    · rw [e,zero_smul]
    · have ne : p ≠ r j := fun t => hp (t.trans (block j i e))
      rw [hf.left (p,j) ne,smul_zero]
  · rintro ⟨p,i⟩ hp X
    rw [rebase_letter,blend]
    change F.vacuum _ = _
    simp only [Finset.mul_sum,map_sum,mul_smul_comm,map_smul]
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : O j i = 0
    · rw [e,zero_smul]
    · have he : p = r j := (show p = r i from hp).trans (block j i e).symm
      rw [hf.right (p,j) he,smul_zero]

#print axioms TwistedVacuum.contraction_orthogonal
#print axioms TwistedVacuum.rebase_car
#print axioms TwistedVacuum.rebase_filled

end TwistedVacuum
end
