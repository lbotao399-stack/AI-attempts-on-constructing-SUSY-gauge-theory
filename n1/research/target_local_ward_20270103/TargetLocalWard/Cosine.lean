import TargetLocalWard.HessPull

/-! The observed second directional variation of a normalized trace. -/

namespace TargetLocalWard
noncomputable section
theorem cosine_jet (r : ℝ) :
    hess (fun t : ℝ => 1 - Real.cos (r * t)) 1 1 = r ^ 2 := by
  have e : deriv (fun t : ℝ => 1 - Real.cos (r * t)) = fun t => -(-Real.sin (r * t) * r) := by
    funext t
    simpa using ((((hasDerivAt_id' t).const_mul r).cos).const_sub 1).deriv
  have j : iteratedDeriv 2 (fun t : ℝ => 1 - Real.cos (r * t)) 0 = r ^ 2 := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,e]
    simpa [sq] using (((((hasDerivAt_id' (0:ℝ)).const_mul r).sin).neg.mul_const r).neg).deriv
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_succ_apply_right,iteratedFDeriv_one_apply] at j
  exact j

theorem cosine_direction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} (hd : ContDiffAt ℝ 2 F 0) (x : X) (r : ℝ)
    (he : ∀ t : ℝ, F (t • x) = 1 - Real.cos (r * t)) :
    hess F x x = r ^ 2 := by
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have h : F ∘ T = fun t : ℝ => 1 - Real.cos (r * t) := funext he
  have eq := hess_pull T hd 1 1
  rw [h,cosine_jet] at eq
  simpa [T] using eq.symm

end
end TargetLocalWard

#print axioms TargetLocalWard.cosine_jet
#print axioms TargetLocalWard.cosine_direction
