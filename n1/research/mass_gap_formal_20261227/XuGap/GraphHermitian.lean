import XuGap.GraphTwist

/-!
# The skew generator for a Hermitian even smoothed contraction
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D}

def HermitianCore (A : Module.End ℂ D) : Prop :=
  ∀ x y : D, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ

structure OddChargeCore (N Γ Q : Module.End ℂ D) : Prop where
  energy : PowerCore N
  invol : Γ * Γ = 1
  parity : HermitianCore Γ
  charge : HermitianCore Q
  odd : Γ * Q = -(Q * Γ)
  even : Commute N Γ
  time : Commute N Q
  control : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖Q x‖ ≤ K * ‖N x‖

theorem HermitianCore.variation (q : HermitianCore Q) (h : HermitianCore A) :
    CoreSkew (gradedAction Q false A) := by
  intro x y
  simp only [gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,
    inner_sub_left,inner_sub_right,q _ _,h _ _,neg_sub]

theorem OddChargeCore.isometry (q : OddChargeCore N Γ Q) (x : D) : ‖Γ x‖ = ‖x‖ := by
  have e : Γ (Γ x) = x := DFunLike.congr_fun q.invol x
  have h : ⟪Γ x,Γ x⟫_ℂ = ⟪x,x⟫_ℂ := by rw [q.parity,e]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),h,inner_self_eq_norm_sq])

theorem OddChargeCore.skew (q : OddChargeCore N Γ Q) (h : HermitianCore A)
    (e : Commute Γ A) : CoreSkew (twistVariation Γ Q A) := by
  have g : Γ * gradedAction Q false A = -(gradedAction Q false A * Γ) := by
    have h₁ : Γ * (Q * A) = -(Q * A * Γ) := by
      rw [← mul_assoc,q.odd]
      change (-(Q * Γ)) * A = _
      have e' : Q * Γ * A = Q * A * Γ := by rw [mul_assoc,e.eq,mul_assoc]
      exact (neg_mul (Q * Γ) A).trans (congrArg Neg.neg e')
    have h₂ : Γ * (A * Q) = -(A * Q * Γ) := by
      rw [← mul_assoc,e.eq,mul_assoc,q.odd]
      exact (mul_neg A (Q * Γ)).trans (congrArg Neg.neg (mul_assoc A Q Γ).symm)
    rw [gradedAction_even,mul_sub,h₁,h₂,sub_mul]
    abel
  intro x y
  have l : Γ (gradedAction Q false A y) = -gradedAction Q false A (Γ y) :=
    DFunLike.congr_fun g y
  simp only [twistVariation,LinearMap.smul_apply,Module.End.mul_apply,inner_smul_left,
    inner_smul_right,Complex.conj_I,q.parity _ _,q.charge.variation h _ _,l,inner_neg_right,
    neg_mul,mul_neg,neg_neg]

#print axioms XuGap.HermitianCore.variation
#print axioms XuGap.OddChargeCore.isometry
#print axioms XuGap.OddChargeCore.skew

end XuGap
