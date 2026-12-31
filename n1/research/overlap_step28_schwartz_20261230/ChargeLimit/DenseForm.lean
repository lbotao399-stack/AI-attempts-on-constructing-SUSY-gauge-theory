import ChargeLimit.DenseWord

/-! Bounded scalar forms on arbitrary formal words represent
unique bounded operators, with the identical best bound. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Entries (D : Type) [AddCommGroup D] [Module ℂ D] := D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ

namespace Words
variable (W : Words D E) {C : ℝ} {A B : EndOp E}

def Estimate (b : Entries D) (C : ℝ) :=
  ∀ x y, ‖b x y‖ ≤ C * ‖W.eval x‖ * ‖W.eval y‖

omit [CompleteSpace E] in
lemma determine (h : ∀ x y, ⟪W.eval x,A (W.eval y)⟫_ℂ = ⟪W.eval x,B (W.eval y)⟫_ℂ) :
    A = B := by
  exact ContinuousLinearMap.ext (congrFun (W.total.equalizer A.continuous B.continuous
    (funext fun y => W.total.eq_of_inner_right ℂ fun x => h x y)))

omit [CompleteSpace E] in
theorem norm_iff (hc : 0 ≤ C) : ‖A‖ ≤ C ↔
    ∀ x y, ‖⟪W.eval x,A (W.eval y)⟫_ℂ‖ ≤ C * ‖W.eval x‖ * ‖W.eval y‖ := by
  constructor
  · intro ha x y
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_right_comm C, mul_comm _ ‖W.eval x‖]
    exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) (norm_nonneg _)
  intro h
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  refine fun v => W.total.induction_on (p:=fun v => ‖A v‖ ≤ C * ‖v‖)
    v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro y
  apply W.vector_bound _ (by positivity)
  intro x
  rw [norm_inner_symm,mul_right_comm]
  exact h x y

theorem operator (b : Entries D) (hc : 0 ≤ C) (h : W.Estimate b C) :
    ∃ A : EndOp E, ∀ x y, ⟪W.eval x,A (W.eval y)⟫_ℂ = b x y := by
  choose m hm using fun x => W.represent (b x) (h x)
  let l : D →ₗ[ℂ] E :=
    { toFun := m
      map_add' := fun x y => W.total.eq_of_inner_left ℂ fun z => by
        simp only [inner_add_left,hm,map_add,LinearMap.add_apply]
      map_smul' := fun c x => W.total.eq_of_inner_left ℂ fun y => by
        simp only [inner_smul_left,hm,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,
          RingHom.id_apply] }
  have hb (x) : ‖l x‖ ≤ C * ‖W.eval x‖ := by
    refine W.vector_bound (fun y => ?_) (by positivity)
    change ‖⟪m x,W.eval y⟫_ℂ‖ ≤ _
    rw [hm]
    exact h x y
  obtain ⟨A,hA⟩ := W.extend l hb
  refine ⟨ContinuousLinearMap.adjoint A,fun x y => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right,hA]
  exact hm x y

end Words
end ChargeLimit.Heat
