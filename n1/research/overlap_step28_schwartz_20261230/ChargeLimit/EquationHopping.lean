import ChargeLimit.EquationAdjoint

/-! The signed derivative of the hopping matrix, with the actual seam sign. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

variable (r : Bool) (cut : Lattice N) (V : GaugeField N) (e : Edge N) (a : Fin 3)

def hop (i : Fin 4) : FieldOp N :=
  of fun p q => if p.1 + unitStep i = q.1 then
    (if p.1 i = cut i then -1 else 1) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 *
      (if (p.1,i) = e then adjVelocity r a (V e) else 0) p.2.2 q.2.2) else 0

lemma adj_entry (l : Edge N) (b c : Fin 3) :
    HasDerivAt (fun t => adjoint (turn r e a t V l) b c)
      ((if l = e then adjVelocity r a (V e) else 0) b c) 0 := by
  by_cases h : l = e
  · subst l
    rw [if_pos rfl]
    exact (Matrix.entryLinearMap ℝ ℂ b c).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (0:ℝ) (adjVelocity_deriv r e a V)
  simp only [untouched h,if_neg h]
  exact hasDerivAt_const _ _

theorem hop_deriv (i : Fin 4) :
    HasDerivAt (fun t => hopping cut (turn r e a t V) i) (hop r cut V e a i) 0 := by
  refine matrix_deriv fun p q => ?_
  simp only [hopping,hop,of_apply]
  by_cases h : p.1 + unitStep i = q.1
  · simp only [if_pos h]
    exact HasDerivAt.const_mul _ (HasDerivAt.const_mul _ (adj_entry _ _ _ _ _ _ _))
  simp only [if_neg h]
  exact hasDerivAt_const _ _

lemma hop_cont (i : Fin 4) : Continuous (fun V => hop r cut V e a i) := by
  refine continuous_matrix fun p q => ?_
  simp only [hop,of_apply]
  split_ifs
  all_goals first | exact continuous_const | skip
  all_goals exact continuous_const.mul (continuous_const.mul
    (((adjVelocity_cont r a).comp (continuous_apply e)).matrix_elem _ _))

lemma hop_left (i : Fin 4) : hop false cut V e a i = hoppingSlope cut V e a i := by
  ext p q
  simp only [hop,hoppingSlope,of_apply]
  by_cases h : (p.1,i) = e
  · subst e; rfl
  simp only [if_neg h]

end ChargeLimit.Equation
