import Paper.Bilinear

/-! The coupled reading before dividing out the artificial Gaussian. Both matrices may have a kernel. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

abbrev kernel (C B : Matrix n n ℂ) := fromBlocks (-C) 0 0 B

def read (C B : Matrix n n ℂ) : Grass (n ⊕ n) →ₗ[ℂ] ℂ where
  toFun Y := berezinOn (gaussianOn (kernel C B) * Y)
  map_add' Y Z := by rw [mul_add, map_add]
  map_smul' c Y := by rw [mul_smul_comm, map_smul, RingHom.id_apply]

theorem parts (C B : Matrix n n ℂ) (p : n ⊕ n) (Y : Grass (n ⊕ n)) :
    read C B (Y * slopeForm (kernel C B) p) = -read C B (deriv p Y) := by
  let M := kernel C B
  have cen : ∀ y : Grass (n ⊕ n), gaussianOn M * y = y * gaussianOn M :=
    fun y => (Subalgebra.mem_center_iff.mp (exp_central (form_even M)) y).symm
  have h := berezin_deriv p (Y * gaussianOn M)
  rw [passes_gaussian, deriv_gaussian, map_add, ← cen (deriv _ _), ← mul_assoc,
    ← cen, mul_assoc] at h
  exact eq_neg_of_add_eq_zero_left h

theorem raw_slope (C : Matrix n n ℂ) (b : Bᵀ = -B) (r : n) :
    slopeForm (kernel C B) (Sum.inr r) =
    -∑ q, B r q • (gen (Sum.inr q) : Grass (n ⊕ n)) := by
  unfold slopeForm kernel
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, sub_self, zero_smul, Finset.sum_const_zero,
    zero_add, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have t : B q r = -B r q := congrFun (congrFun b r) q
  rw [t, ← neg_smul]
  congr 1
  ring

end
end TargetThinGluino

#print axioms TargetThinGluino.kernel
#print axioms TargetThinGluino.read
#print axioms TargetThinGluino.parts
#print axioms TargetThinGluino.raw_slope
