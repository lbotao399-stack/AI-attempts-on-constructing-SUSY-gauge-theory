import ReadingFit.Diagonal

/-! The column obtained on the right by inversion has all prescribed readings. No covariance of the block inverse is assumed. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}
variable (T : Tests X V)
variable {D : Family V X}

def normalized (P : ∀ n, X →ₗ[ℂ] V n) (d : ℕ) (C : V d →ₗ[ℂ] Responses X) : Prop :=
  (∀ x, P d (C x 0) = x) ∧ (∀ x, readings P false d (C x) = 0)

theorem normalized_iff {P : ∀ n, X →ₗ[ℂ] V n} : normalized P d (D d) ↔ Fixed P D d := by
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h m u α a k x
    have e : α ≠ 0 ∨ m < d := by
      by_cases t : m = d
      · exact Or.inl (k t)
      · right; omega
    exact congrFun (h x) (⟨(m,α),u,a,Or.inr e⟩ : Menu false d)
  · intro h x
    funext i
    apply h _ (valid i).1 _ (valid i).2
    exact fun v => False.elim ((reduced i).ne v)

variable {B : V d →ₗ[ℂ] Responses X}

def Tests.next (u : Bijective (T.diagonal D d B)) : V d →ₗ[ℂ] Responses X :=
  (T.leftover D d B).comp (LinearEquiv.ofBijective _ u).symm.toLinearMap

theorem Tests.next_at (u : Bijective (T.diagonal D d B)) (v : V d) :
    T.next u (T.diagonal D d B v) = T.leftover D d B v := by
  change T.leftover D d B ((LinearEquiv.ofBijective _ u).symm
    ((LinearEquiv.ofBijective _ u) v)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem Tests.next_valid (h : OnMenu T.read D false d)
    (u : Bijective (T.diagonal D d B)) : normalized T.read d (T.next u) := by
  constructor
  · intro x
    obtain ⟨v,rfl⟩ := u.2 x
    rw [T.next_at]
    rfl
  · intro x
    obtain ⟨v,rfl⟩ := u.2 x
    rw [T.next_at]
    exact h.zero _

theorem Tests.next_turn (hd : 0 < d) (h : OnMenu T.read D false d) (g : T.allowed D false d)
    (r : ∀ v, T.act (B v) = B (T.spin d v)) (u : Bijective (T.diagonal D d B)) (x : V d) :
    T.act (T.next u x) = T.next u (T.spin d x) := by
  obtain ⟨v,rfl⟩ := u.2 x
  rw [← T.diagonal_turn hd h g r,T.next_at,T.next_at,T.leftover_turn h g r]

end ReadingFit

#print axioms ReadingFit.normalized_iff
#print axioms ReadingFit.Tests.next_at
#print axioms ReadingFit.Tests.next_valid
#print axioms ReadingFit.Tests.next_turn
