import LocalBounds.Common

/-!
# Extension of a local supersymmetry variation from the generators

For a homogeneous field A the twisted derivation below is the
supercommutator. Stability of the algebra follows by the product rule.
It suffices to know locality of the variation on elementary smears.
-/
noncomputable section
open Set
namespace XuGap
open Compose

set_option maxHeartbeats 600000
variable {R : Type*} [Ring R] [Algebra ℂ R] {Γ Q A : R}

omit [Algebra ℂ R] in
private theorem twist_mul (h : Γ * Γ = 1) (a b : R) :
    Γ * (a*b) * Γ = (Γ*a*Γ) * (Γ*b*Γ) := by
  calc
    _ = (Γ*a) * (Γ*Γ) * (b*Γ) := by rw [h,mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

omit [Algebra ℂ R] in
private theorem super_product (h : Γ*Γ = 1) (a b : R) :
    Q*(a*b) - (Γ*(a*b)*Γ)*Q =
      (Q*a - (Γ*a*Γ)*Q)*b + (Γ*a*Γ)*(Q*b - (Γ*b*Γ)*Q) := by
  rw [twist_mul h,sub_mul,mul_sub]
  simp only [mul_assoc]
  abel

private def closedPart (Γ Q : R) (h : Γ*Γ = 1) (V : Subalgebra ℂ R) : Subalgebra ℂ R where
  carrier := {a | a ∈ V ∧ Γ*a*Γ ∈ V ∧ Q*a - (Γ*a*Γ)*Q ∈ V}
  algebraMap_mem' z := by
    change _ ∈ V ∧ _ ∈ V ∧ _ ∈ V
    rw [← Algebra.commutes z Γ,mul_assoc,h,mul_one,Algebra.commutes z Q,sub_self]
    exact ⟨V.algebraMap_mem _,V.algebraMap_mem _,V.zero_mem⟩
  add_mem' := by
    rintro a b ⟨ha,ga,da⟩ ⟨hb,gb,db⟩
    refine ⟨V.add_mem ha hb,?_,?_⟩
    · rw [mul_add,add_mul]
      exact V.add_mem ga gb
    · convert V.add_mem da db using 1
      rw [mul_add,mul_add,add_mul,add_mul]
      abel
  mul_mem' := by
    rintro a b ⟨ha,ga,da⟩ ⟨hb,gb,db⟩
    refine ⟨V.mul_mem ha hb,?_,?_⟩
    · rw [twist_mul h]
      exact V.mul_mem ga gb
    · rw [super_product h]
      exact V.add_mem (V.mul_mem da hb) (V.mul_mem ga db)

theorem Compose.twisted_closure (h : Γ*Γ = 1) (gen : Set R)
    (hg : ∀ a ∈ gen, Γ*a*Γ ∈ Algebra.adjoin ℂ gen ∧
      Q*a - (Γ*a*Γ)*Q ∈ Algebra.adjoin ℂ gen)
    (ha : A ∈ Algebra.adjoin ℂ gen) :
    Γ*A*Γ ∈ Algebra.adjoin ℂ gen ∧ Q*A - (Γ*A*Γ)*Q ∈ Algebra.adjoin ℂ gen := by
  have sub : Algebra.adjoin ℂ gen ≤ closedPart Γ Q h (Algebra.adjoin ℂ gen) :=
    Algebra.adjoin_le fun a hx => ⟨Algebra.subset_adjoin hx,hg a hx⟩
  exact (sub ha).2

theorem Compose.graded_derivative {σ : ℂ} (odd : Γ * Q = -(Q * Γ))
    (grade : A * Γ = σ • (Γ * A)) :
    (Q*A - σ • (A*Q))*Γ = (-σ) • (Γ*(Q*A - σ • (A*Q))) := by
  have e : Q*Γ = -(Γ*Q) := by rw [odd,neg_neg]
  calc
    _ = σ • ((Q*Γ)*A) + σ • (σ • ((Γ*A)*Q)) := by
      rw [sub_mul,smul_mul_assoc,mul_assoc Q A,mul_assoc A Q,e,grade,mul_smul_comm,
        mul_neg,← mul_assoc A Γ,grade,smul_mul_assoc,smul_neg,sub_neg_eq_add,← mul_assoc Q Γ,e]
    _ = _ := by
      rw [e,neg_mul,smul_neg,mul_sub,mul_smul_comm,neg_smul,smul_sub]
      simp only [mul_assoc]
      abel

#print axioms XuGap.Compose.twisted_closure
#print axioms XuGap.Compose.graded_derivative
end XuGap
