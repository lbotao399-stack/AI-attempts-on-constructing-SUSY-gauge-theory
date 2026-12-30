import PairObserver.Resolution

/-! Summing absolute values after both endpoint resolutions. The height count is absent. -/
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

def entry (i j : σ) := ⟪act (E.P i) x, act A (act (E.P j) y)⟫_ℂ

def variation : ℝ := ∑ i, ∑ j, ‖entry E A x y i j‖

theorem var_nonneg : 0 ≤ variation E A x y := by
  unfold variation
  positivity

theorem var_sub (B : Matrix ι ι ℂ) :
    variation E (A - B) x y ≤ variation E A x y + variation E B x y := by
  rw [variation,variation,variation,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold entry
  rw [act_diff,inner_sub_right]
  exact norm_sub_le _ _

theorem sandwiched (i j : σ) :
    ‖entry E A x y i j‖ ≤
      (‖act (E.P i) x‖ * ‖act (E.P j) y‖) * ‖E.P i * A * E.P j‖ := by
  have h : entry E A x y i j =
      ⟪act (E.P i) x,act (E.P i * A * E.P j) (act (E.P j) y)⟫_ℂ := by
    rw [entry, pull, pull, E.self, ← compose, ← compose, ← compose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc,E.proj, ← compose,
      Matrix.mul_assoc (E.P i * A),E.proj]
  rw [h]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (acting _ _) (norm_nonneg _)).trans_eq ?_
  ring

theorem var_hs : variation E A x y ≤ ‖x‖ * ‖y‖ * Real.sqrt (size A) := by
  let f (z : σ × σ) := ‖act (E.P z.1) x‖ * ‖act (E.P z.2) y‖
  let g (z : σ × σ) := ‖E.P z.1 * A * E.P z.2‖
  have a : ∑ z, (f z)^2 = (‖x‖ * ‖y‖)^2 := by
    rw [Fintype.sum_prod_type]
    simp only [f,mul_pow,← mul_sum,← sum_mul,E.pythagoras]
  have b : ∑ z, (g z)^2 ≤ size A := by
    rw [Fintype.sum_prod_type,← E.square A]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => op_bound _
  have c := sum_mul_sq_le_sq_mul_sq Finset.univ f g
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (size_nonneg _)]
  refine le_trans ?_ ((c.trans (mul_le_mul_of_nonneg_left b
    (sum_nonneg fun i _ => sq_nonneg _))).trans_eq (by rw [a]))
  refine pow_le_pow_left₀ (var_nonneg _ _ _ _) ?_ 2
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => sandwiched E A x y i j

#print axioms PairObserver.entry
#print axioms PairObserver.variation
#print axioms PairObserver.var_nonneg
#print axioms PairObserver.var_sub
#print axioms PairObserver.sandwiched
#print axioms PairObserver.var_hs

end PairObserver
end
