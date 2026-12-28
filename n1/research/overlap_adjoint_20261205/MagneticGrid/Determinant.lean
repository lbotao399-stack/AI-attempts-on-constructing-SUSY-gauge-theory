import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Absolute determinant of an occupied reading

The source and target frames need only induce the same norm on
coordinates. There is no normality hypothesis on the reading.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Polynomial
variable {m : ℕ}

theorem root_vector (D : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) (hz : z ∈ D.charpoly.roots) :
    ∃ v ≠ 0, D *ᵥ v = z • v := by
  have h := (Polynomial.mem_roots D.charpoly_monic.ne_zero).mp hz
  rw [IsRoot,charpoly,eval_det,matPolyEquiv_charmatrix,eval_sub,eval_X,eval_C] at h
  obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [sub_mulVec,sub_eq_zero] at e
  refine ⟨v,hv,e.symm.trans ?_⟩
  exact funext fun i => Matrix.mulVec_diagonal (fun _ => z) v i

theorem root_product (s : Multiset ℂ) (c : ℝ) (hc : 0 ≤ c) (hs : ∀ z ∈ s, c ≤ ‖z‖) :
    c ^ s.card ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z t ih =>
    rw [Multiset.card_cons,pow_succ',Multiset.prod_cons,norm_mul]
    exact mul_le_mul (hs z (by simp)) (ih (fun y hy => hs y (by simp [hy])))
      (pow_nonneg hc _) (norm_nonneg _)

theorem determinant_floor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Matrix (Fin m) (Fin m) ℂ) (L R : (Fin m → ℂ) →ₗ[ℂ] E)
    (inj : Function.Injective L) (same : ∀ v, ‖R v‖ = ‖L v‖)
    {c : ℝ} (hc : 0 ≤ c) (bound : ∀ v, c * ‖L v‖ ≤ ‖R (D *ᵥ v)‖) :
    c ^ m ≤ ‖D.det‖ := by
  have deg := Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits D.charpoly)
  rw [Polynomial.map_id,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] at deg
  rw [Matrix.det_eq_prod_roots_charpoly]
  refine (congrArg (fun k => c^k) deg).le.trans (root_product _ _ hc ?_)
  intro z hz
  obtain ⟨v,hv,e⟩ := root_vector D z hz
  have h := bound v
  rw [e,map_smul,norm_smul,same] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr (fun he => hv (inj (he.trans (map_zero L).symm))))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.root_vector
#print axioms XuGap.MagneticGrid.root_product
#print axioms XuGap.MagneticGrid.determinant_floor
