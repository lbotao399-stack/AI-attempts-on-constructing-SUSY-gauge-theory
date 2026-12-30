import Paper.SampleModes
import Paper.TwoPoint

/-! # A nonsingular witness for the two-point function

The vacuum and two-point numerator both vanish on the eight-mode
background. Instead, test the determinant after sampling those eight
modes. If it and the vacuum are nonzero, the numerator is nonzero. -/

namespace Paper.PairFlip
open Matrix FlatMode
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} (x y : Lattice N)

def sites : Fin 4 → Lattice N := ![x,x,y,y]

lemma zero_row (K : FieldOp N) (h : onSpin gammaFive*K + K*onSpin gammaFive=0)
    (t : ∀ b, row x y 0 b K=0) (s : Fin 4) (b : Fin 3) :
    K (x,0,0) (sites x y s,s,b) = 0 := by
  have q := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).mp
    (show Complex.normSq (K (x,0,0) (y,2,b)) + Complex.normSq (K (x,0,0) (y,3,b)) = 0 from t b)
  have e (j : Fin 4) := congrArg (fun M : FieldOp N => M (x,0,0) (x,j,b)) h
  simp only [Matrix.add_apply,spin_left,spin_right,Matrix.zero_apply] at e
  fin_cases s
  · simpa [sites,gammaFive,Fin.sum_univ_four] using e 0
  · simpa [sites,gammaFive,Fin.sum_univ_four] using e 1
  · exact Complex.normSq_eq_zero.mp q.1
  · exact Complex.normSq_eq_zero.mp q.2

lemma row_test (D : FieldOp N) (n : D.det ≠ 0)
    (t : ∀ s b, propagator D (x,0,0) (sites x y s,s,b)=0) :
    (D-sample (sites x y)).det = 0 := by
  let u : Component N → ℂ := Pi.single (x,0,0) 1
  let v := u ᵥ* D⁻¹
  have a : v ᵥ* D = u := by
    rw [show v=u ᵥ* D⁻¹ from rfl,vecMul_vecMul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr n),
      vecMul_one]
  have b : v ᵥ* sample (sites x y) = u := by
    funext ⟨z,s,b⟩
    rw [sample,vecMul_diagonal]
    split
    · rename_i d
      change b ≠ 2 ∧ z = sites x y s at d
      rw [d.2,mul_one]
      have e := t s b
      rw [propagator,Matrix.sub_apply,sub_eq_zero] at e
      simp only [v,u,single_one_vecMul,Matrix.row_apply,e,Matrix.one_apply,Pi.single_apply,eq_comm]
    rename_i d
    rw [mul_zero,show u = Pi.single (x,0,0) 1 from rfl,Pi.single_apply,if_neg]
    intro h
    apply d
    rw [h]
    simp [sites]
  apply exists_vecMul_eq_zero_iff.mp
  refine ⟨v,?_,by rw [vecMul_sub,a,b,sub_self]⟩
  intro hv
  rw [hv,zero_vecMul] at a
  have d := congrFun a (x,0,0)
  simp [u] at d

theorem two_ne (cut : Lattice N) (V : GaugeField N) (r : Regular V)
    (n : (overlap cut V).det ≠ 0)
    (p : (overlap cut V-sample (sites x y)).det ≠ 0) (W : GaugeField (N*2)) :
    reading cut V (positions x y) W ≠ 0 := by
  change reading cut V (positions x y) (trivialField (N*2)) ≠ 0
  have z : gluinoIntegral cut V 0 0 ≠ 0 := by
    intro z
    have e := gluino_sq cut V r 0
    rw [massless,z,zero_pow (by decide)] at e
    exact n e.symm
  rw [two x y cut V r n,← Complex.ofReal_sum]
  refine mul_ne_zero (by norm_num) (mul_ne_zero z (Complex.ofReal_ne_zero.mpr ?_))
  let K := propagator (overlap cut V)
  have q (f : Fin 2 → Fin 3) (_ : f ∈ (Finset.univ : Finset (Fin 2 → Fin 3))) :
      0 ≤ row x y (f 0) (f 1) K :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  intro e
  apply p
  refine row_test x y _ n (zero_row x y K (anti cut V r n) fun b => ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg q).mp e ![0,b] (Finset.mem_univ _)

end
end Paper.PairFlip
