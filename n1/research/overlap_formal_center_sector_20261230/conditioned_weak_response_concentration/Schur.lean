import Std

namespace WeakSchur

/-- The inverse power bound per term after hard elimination. -/
def inverseDegree : List Nat → Nat
  | [] => 0
  | j :: js => (j-1) + inverseDegree js

theorem accounting (js : List Nat) (pos : ∀ j ∈ js, 0 < j) :
    inverseDegree js + js.length = js.sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have h := pos j (by simp)
    have e := ih (fun k hk => pos k (by simp [hk]))
    simp only [inverseDegree, List.length_cons, List.sum_cons]
    omega

theorem above (js : List Nat) (pos : ∀ j ∈ js, 0 < j) (avoid : 1 ∉ js) :
    2 * js.length ≤ js.sum ∧
      (js.sum = 2 * js.length → ∀ j ∈ js, j = 2) := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have h := pos j (by simp)
    have h' : j ≠ 1 := by intro he; subst j; simp at avoid
    have hh := ih (fun k hk => pos k (by simp [hk]))
      (fun hk => avoid (List.mem_cons_of_mem _ hk))
    simp only [List.length_cons, List.sum_cons]
    constructor
    · omega
    · intro eq k hk
      rcases List.mem_cons.mp hk with e|hmem
      · omega
      · exact hh.2 (by omega) k hmem

/-- In degree 2d of a d-line border with zero constant,
the only contribution avoiding first jets has all quadratic columns. -/
theorem border (a : Nat) (js : List Nat) (pos : ∀ j ∈ js, 0 < j)
    (order : a + js.sum = 2 * js.length) :
    a + inverseDegree js = js.length ∧
    (1 ∈ js ∨ (a = 0 ∧ ∀ j ∈ js, j = 2)) := by
  have e := accounting js pos
  refine ⟨by omega, ?_⟩
  by_cases h : 1 ∈ js
  · exact Or.inl h
  · have hh := above js pos h
    exact Or.inr ⟨by omega, hh.2 (by omega)⟩

/-- Common-unit column prices. At a fixed perturbation order they include
the coefficient constant and any finite sum over velocity components. -/
def product (b : Nat → Nat) : List Nat → Nat
  | [] => 1
  | j :: js => b j * product b js

theorem envelope (U C : Nat) (b : Nat → Nat)
    (bound : ∀ j, b j ≤ C * U^(j-1)) (js : List Nat) :
    product b js ≤ C^js.length * U^inverseDegree js := by
  induction js with
  | nil => simp [product, inverseDegree]
  | cons j js ih =>
    rw [product, inverseDegree, Nat.pow_add, List.length_cons, Nat.pow_succ, Nat.mul_comm (C ^ js.length),
        Nat.mul_mul_mul_comm C _ (U ^ (j - 1))]
    exact Nat.mul_le_mul (bound j) ih

theorem gain (U C D : Nat) (b : Nat → Nat)
    (bound : ∀ j, b j ≤ C * U^(j-1)) (small : D * b 1 ≤ C) (js : List Nat)
    (hit : 1 ∈ js) : D * product b js ≤ C^js.length * U^inverseDegree js := by
  induction js with
  | nil => simp at hit
  | cons j js ih =>
    rw [product, inverseDegree, Nat.pow_add, List.length_cons, Nat.pow_succ, Nat.mul_comm (C ^ js.length),
        Nat.mul_mul_mul_comm C _ (U ^ (j - 1))]
    rcases List.mem_cons.mp hit with h|h
    · subst j
      rw [← Nat.mul_assoc, Nat.pow_zero, Nat.mul_one]
      exact Nat.mul_le_mul small (envelope U C b bound js)
    · rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul (bound j) (ih h)

end WeakSchur
