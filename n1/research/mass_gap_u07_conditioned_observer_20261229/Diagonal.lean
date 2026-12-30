import PairObserver.Variation

/-! Diagonal factors cost only the norm of one endpoint. The other factor may mix all cells. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
variable (E : Resolution ι σ) (A : Matrix ι ι ℂ) (x y : vec ι)

theorem commute_adjoint (h : ∀ i, E.P i * A = A * E.P i) (i : σ) :
    E.P i * Aᴴ = Aᴴ * E.P i := by
  simpa only [conjTranspose_mul, E.self] using congrArg Matrix.conjTranspose (h i).symm

theorem move_left (B : Matrix ι ι ℂ) (h : ∀ i, E.P i * A = A * E.P i) :
    variation E (A * B) x y = variation E B (act Aᴴ x) y := by
  unfold variation entry
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [compose, ← compose (E.P i) Aᴴ, commute_adjoint E A h, compose, pull Aᴴ,
    conjTranspose_conjTranspose]

theorem var_id : variation E 1 x y ≤ ‖x‖ * ‖y‖ := by
  classical
  have a (i) : ∑ j, ‖entry E 1 x y i j‖ ≤ ‖act (E.P i) x‖ * ‖act (E.P i) y‖ := by
    rw [sum_eq_single i]
    · rw [entry,unit_act]
      exact norm_inner_le_norm _ _
    · intro j _ hj
      rw [entry,unit_act,pull,E.self,← compose,E.apart i j (Ne.symm hj),act_zero,
        inner_zero_right,norm_zero]
    simp
  refine (sum_le_sum fun i _ => a i).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖act (E.P i) x‖) (fun i => ‖act (E.P i) y‖)).trans_eq ?_
  rw [E.pythagoras,E.pythagoras,mul_pow]

theorem var_diagonal (h : ∀ i, E.P i * A = A * E.P i) :
    variation E A x y ≤ ‖act Aᴴ x‖ * ‖y‖ := by
  exact (show variation E A x y = variation E 1 (act Aᴴ x) y by
    simpa only [Matrix.mul_one] using move_left E A x y 1 h).trans_le (var_id E _ _)

theorem var_operator (h : ∀ i, E.P i * A = A * E.P i) :
    variation E A x y ≤ ‖A‖ * ‖x‖ * ‖y‖ := by
  have a := acting Aᴴ x
  rw [l2_opNorm_conjTranspose] at a
  exact (var_diagonal E A x y h).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))

#print axioms PairObserver.commute_adjoint
#print axioms PairObserver.move_left
#print axioms PairObserver.var_id
#print axioms PairObserver.var_diagonal
#print axioms PairObserver.var_operator

end PairObserver
end
