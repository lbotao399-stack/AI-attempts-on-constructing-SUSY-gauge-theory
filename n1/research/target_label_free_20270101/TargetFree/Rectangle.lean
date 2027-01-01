import TargetFree.NoScalar
import TargetFree.Recentering

/-! Undo the change of columns even when the list of spectators is longer. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

theorem cancel_square (M : Matrix Panel Labels ℂ) (A : Matrix Labels Labels ℂ)
    (h : Function.Injective (M * A).mulVec) :
    Function.Injective M.mulVec ∧ IsUnit A := by
  have ha : IsUnit A := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u v e
    apply h
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,e]
  refine ⟨?_,ha⟩
  intro u v huv
  have r (x : Labels → ℂ) : A *ᵥ A⁻¹ *ᵥ x = x := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha),
      Matrix.one_mulVec]
  have e : A⁻¹ *ᵥ u = A⁻¹ *ᵥ v := by
    apply h
    rw [← Matrix.mulVec_mulVec _ M,← Matrix.mulVec_mulVec _ M,r,r,huv]
  exact (r u).symm.trans ((congrArg A.mulVec e).trans (r v))

theorem unmix_long (Q : Bare →ₗ[ℂ] (Panel → ℂ)) (v : Labels → Bare)
    (A : Matrix Labels Labels ℂ)
    (h : Function.Injective (Matrix.of fun i j => Q (change v A j) i).mulVec) :
    LinearIndependent ℂ (fun j => Q (v j)) ∧ IsUnit A := by
  let M : Matrix Panel Labels ℂ := Matrix.of fun i j => Q (v j) i
  have e : (Matrix.of fun i j => Q (change v A j) i) = M * A := by
    ext i j
    simp only [M,of_apply,change,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e] at h
  obtain ⟨hm,ha⟩ := cancel_square M A h
  exact ⟨Matrix.mulVec_injective_iff.mp hm,ha⟩

end
end TargetFree

#print axioms TargetFree.cancel_square
#print axioms TargetFree.unmix_long
