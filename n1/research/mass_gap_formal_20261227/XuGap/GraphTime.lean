import XuGap.GraphHermitian

/-!
# Integer energy loss from the smoothed contraction and all its time derivatives
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D}

/-- Bounded time derivatives including the zeroth. -/
def SmoothContraction (N A : Module.End ℂ D) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D, ‖(((gradedAction N false)^j) A) x‖ ≤ C * ‖x‖

theorem charge_cost (a : PowerCore N)
    {K C L : ℝ} (hk : 0 ≤ K) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (q : ∀ x, ‖Q x‖ ≤ K * ‖N x‖)
    (h : ∀ x, ‖A x‖ ≤ C * ‖x‖)
    (k : ∀ x, ‖gradedAction N false A x‖ ≤ L * ‖x‖)
    (x : D) : ‖gradedAction Q false A x‖ ≤ (K*(C+L)+C*K) * ‖N x‖ := by
  have g : ‖N (A x)‖ ≤ (C+L)*‖N x‖ := by
    have e : N (A x) = A (N x) + gradedAction N false A x := by
      rw [gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply]
      abel
    rw [e,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h _) ((k x).trans
      (mul_le_mul_of_nonneg_left (a.grows _) hl)))
  rw [gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    add_mul,mul_assoc,mul_assoc]
  exact (norm_sub_le _ _).trans (add_le_add
    ((q _).trans (mul_le_mul_of_nonneg_left g hk))
    ((h _).trans (mul_le_mul_of_nonneg_left (q _) hc)))

theorem OddChargeCore.deriv (q : OddChargeCore N Γ Q) (A : Module.End ℂ D) (j : ℕ) :
    ((gradedAction N false)^j) (twistVariation Γ Q A) =
      twistVariation Γ Q (((gradedAction N false)^j) A) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,ih,Module.End.mul_apply]
    unfold twistVariation
    rw [map_smul,← Bool.false_xor false,gradedAction_product]
    simp only [Bool.false_xor, Bool.false_eq_true,if_false,
      gradedAction_commute N Q _ q.time,show gradedAction N false Γ = 0 from
        by rw [gradedAction_even,q.even.eq,sub_self],zero_mul,zero_add]

theorem OddChargeCore.regular (q : OddChargeCore N Γ Q) (h : SmoothContraction N A) :
    EnergyRegular N (twistVariation Γ Q A) := by
  intro j
  obtain ⟨K,hk,k⟩ := q.control
  obtain ⟨C,hc,c⟩ := h j
  obtain ⟨L,hl,l⟩ := h (j+1)
  rw [pow_succ' _ j] at l
  refine ⟨K*(C+L)+C*K,by positivity,fun x => ?_⟩
  rw [q.deriv,twistVariation,LinearMap.smul_apply,Module.End.mul_apply,
    norm_smul,Complex.norm_I,one_mul,q.isometry]
  exact charge_cost q.energy hk hc hl k c l x

#print axioms XuGap.charge_cost
#print axioms XuGap.OddChargeCore.deriv
#print axioms XuGap.OddChargeCore.regular

end XuGap
