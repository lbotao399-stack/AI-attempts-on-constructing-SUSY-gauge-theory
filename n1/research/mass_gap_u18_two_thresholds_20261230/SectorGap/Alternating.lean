import SectorGap.Stieltjes
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Factorial bounds on alternating scalar words

For Q = A♯ A this criterion involves 4n repetitions of A or A♯
between the same two vectors. It includes no inverse, resolvent,
cutoff in an energy band or second field.
-/

noncomputable section
open Filter
open scoped InnerProductSpace
namespace SectorGap.Defect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {Q : Module.End ℂ E} {x : E}

def Alternating (Q : Module.End ℂ E) (x : E) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
    (⟪x,(Q^(2*n)) x⟫_ℂ).re ≤ C^(4*n) * (Nat.factorial (4*n) : ℝ)

theorem insert_unit {n : ℕ} {B : ℝ} (h : ∀ k ≤ n, ‖(Q^k) x‖ ≤ B) :
    ‖((1+Q)^n) x‖ ≤ 2^n * B := by
  induction n generalizing x with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    have f := ih (x := x) fun k hk => h k (Nat.le_succ_of_le hk)
    have g := ih (x := Q x) fun k hk => by
      rw [← Module.End.mul_apply,← pow_succ]
      exact h _ (Nat.succ_le_succ hk)
    rw [pow_succ,Module.End.mul_apply,LinearMap.add_apply,Module.End.one_apply,map_add]
    exact (norm_add_le _ _).trans ((add_le_add f g).trans_eq (by rw [pow_succ]; ring))

theorem move_powers (sym : ∀ y z, ⟪Q y,z⟫_ℂ = ⟪y,Q z⟫_ℂ) (n : ℕ) (x y : E) :
    ⟪(Q^n) x,y⟫_ℂ = ⟪x,(Q^n) y⟫_ℂ := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [pow_succ',Module.End.mul_apply,sym,ih]
    rw [pow_succ,Module.End.mul_apply]

theorem shifted (sym : ∀ y z, ⟪Q y,z⟫_ℂ = ⟪y,Q z⟫_ℂ)
    (h : Alternating Q x) : Growth (1+Q) x := by
  obtain ⟨C,hC,b⟩ := h
  let B := max C ‖x‖
  have c : 1 ≤ B := hC.trans (le_max_left _ _)
  have bp := one_pos.trans_le c
  refine ⟨2*(B*4),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have high : B ≤ B*4*n := by nlinarith
  have top := c.trans high
  have w (k : ℕ) (hk : k ≤ n) : ‖(Q^k) x‖ ≤ (B*4*n)^(2*n) := by
    rcases k.eq_zero_or_pos with rfl|p
    · rw [pow_zero,Module.End.one_apply]
      refine (show ‖x‖ ≤ B from le_max_right _ _).trans (high.trans ?_)
      simpa using pow_le_pow_right₀ top (show 1 ≤ 2*n by omega)
    have left : ‖(Q^k) x‖ ^ 2 = (⟪x,(Q^(2*k)) x⟫_ℂ).re := by
      rw [← self_re,move_powers sym,← Module.End.mul_apply,← pow_add,two_mul]
    have fac : (Nat.factorial (4*k) : ℝ) ≤ (4*(n:ℝ))^(4*n) := by
      exact_mod_cast (Nat.factorial_le (Nat.mul_le_mul_left 4 hk)).trans (Nat.factorial_le_pow _)
    have power : C^(4*k) ≤ B^(4*n) :=
      (pow_le_pow_right₀ hC (Nat.mul_le_mul_left 4 hk)).trans
        (pow_le_pow_left₀ (zero_le_one.trans hC) (le_max_left _ _) _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [left]
    refine (b k p).trans ((mul_le_mul power fac (by positivity) (by positivity)).trans_eq ?_)
    rw [← mul_pow,← mul_assoc,← pow_mul,show 2*n*2 = 4*n by omega]
  calc
    _ ≤ 2^n * (B*4*n)^(2*n) := insert_unit w
    _ ≤ 2^(2*n) * (B*4*n)^(2*n) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (show n ≤ 2*n by omega)) (by positivity)
    _ = _ := by rw [← mul_pow]; ring

end SectorGap.Defect
#print axioms SectorGap.Defect.insert_unit
#print axioms SectorGap.Defect.move_powers
#print axioms SectorGap.Defect.shifted
