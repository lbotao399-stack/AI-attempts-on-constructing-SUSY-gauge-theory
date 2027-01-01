import TargetOverlapRow.Cauchy

/-! Restriction to the real link tangent for a generally noncommuting perturbation. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
theorem approximate_smooth (m : ℕ) :
    Differentiable ℝ (fun A : Op n => approxP A m) := by
  unfold approxP rsApprox rsTerm slack
  fun_prop

theorem complex_real {A : Op n} (s : Safe A) (H : Op n) (m : ℕ) :
    _root_.deriv (fun z : ℂ => projector (A + z • H) - approxP (A + z • H) m) 0 =
      fderiv ℝ projector A H - fderiv ℝ (fun T => approxP T m) A H := by
  let f := fun z : ℂ => projector (A + z • H) - approxP (A + z • H) m
  have z : (0:ℂ) ∈ good A H := by
    simp only [good, Set.mem_setOf_eq, zero_smul, add_zero]
    exact s.good.trans_lt (by norm_num [rho, rate])
  have hf : HasDerivAt f (_root_.deriv f 0) (Complex.ofRealCLM (0:ℝ)) := by
    rw [map_zero]
    exact ((residual A H m).differentiableAt ((good_open A H).mem_nhds z)).hasDerivAt
  have hf' : HasDerivAt (fun y : ℝ => projector (A + y • H) - approxP (A + y • H) m)
      (_root_.deriv f 0) 0 := by
    simpa only [f, Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul,
      Complex.coe_smul] using hf.scomp (0:ℝ) Complex.ofRealCLM.hasDerivAt
  have path : HasDerivAt (fun t : ℝ => A + t • H) H 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const H).const_add A
  have h := (projector_deriv _ (s.good.trans_lt rho_lt)).1.fun_sub
    ((approximate_smooth m) A).hasFDerivAt
  have e : A = (fun t : ℝ => A + t • H) 0 := by simp
  rw [e] at h
  have k := h.comp_hasDerivAt (0:ℝ) path
  simp only [zero_smul, add_zero] at k
  exact hf'.unique k

theorem remainder {A : Op n} (s : Safe A) (H : Op n) (m : ℕ) :
    ‖fderiv ℝ projector A H - fderiv ℝ (fun T => approxP T m) A H‖ ≤
      139264 * ‖H‖ * rate^m := by
  by_cases h : H = 0
  · simp [h]
  rw [← complex_real s]
  exact complex_derivative s (norm_pos_iff.mpr h) m

end
end TargetOverlapRow

#print axioms TargetOverlapRow.approximate_smooth
#print axioms TargetOverlapRow.complex_real
#print axioms TargetOverlapRow.remainder
