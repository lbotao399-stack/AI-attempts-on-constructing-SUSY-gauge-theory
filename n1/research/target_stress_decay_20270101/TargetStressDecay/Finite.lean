import TargetStressDecay.Single
import TargetStressDecay.Little

/-! A finite list of unprojected long heat readings controls all levels at and above the initial energy. Larger energies use only the original polynomial bound. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
def Read (D : ℝ → ℝ) (E : ℝ) := Real.exp 2 * D (1/E)

def Panel (D : ℝ → ℝ) (A C E : ℝ) (m : ℕ) : Prop :=
  1 ≤ C ∧ A * 2^m ≤ C ∧ ∃ J : ℕ, 1 ≤ level E (J+1) ∧
    ∀ j, j ≤ J → Read D (level E j) ≤ C * E^5 * 2^(m*j)

theorem high_level {B : ℝ → ℝ} {A C E : ℝ} {m j : ℕ}
    (p : 0 < E) (q : E ≤ 1) (d : 5 ≤ m) (a : 0 ≤ A)
    (g : ∀ x, 0 < x → B x ≤ A * (1+x)^m)
    (c : A * 2^m ≤ C) (v : 1 ≤ level E j) :
    B (level E j) ≤ C * E^5 * 2^(m*j) := by
  have t := g _ (zero_lt_one.trans_le v)
  calc
    _ ≤ A * (2 * level E j)^m := t.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) m) a)
    _ = A * 2^m * E^m * 2^(m*j) := by
      unfold level
      rw [mul_pow,mul_pow,Nat.mul_comm m j,pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul c
      (pow_le_pow_of_le_one p.le q d) (by positivity) (le_trans (by positivity) c))
      (by positivity)

theorem above_of_panel {B D : ℝ → ℝ} {A C E : ℝ} {m : ℕ}
    (p : 0 < E) (q : E ≤ 1) (d : 5 ≤ m) (a : 0 ≤ A)
    (g : ∀ x, 0 < x → B x ≤ A * (1+x)^m)
    (h : ∀ x, 0 < x → B x ≤ Read D x)
    (v : Panel D A C E m) : Above B C E m := by
  obtain ⟨_,c,J,r,b⟩ := v
  intro j
  rcases le_or_gt j J with l|l
  · exact (h _ (p.trans_le (level_upper j p))).trans (b j l)
  have y : 1 ≤ level E j := r.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) l) p.le)
  exact high_level p q d a g c y

theorem panel_of_long {D : ℝ → ℝ} {A C E W : ℝ} {m : ℕ}
    (h : ∀ r, 1 ≤ r → D r ≤ W/r^5) (w : Real.exp 2 * W ≤ C)
    (p : 0 < E) (q : E ≤ 1) (d : 5 ≤ m) (c : 1 ≤ C) (a : A * 2^m ≤ C) :
    Panel D A C E m := by
  obtain ⟨J,l,r⟩ := exists_nat_pow_near ((one_le_div p).mpr q) (by norm_num : (1:ℝ) < 2)
  refine ⟨c,a,J,?_,fun j u => ?_⟩
  · exact ((div_lt_iff₀ p).mp r).le.trans_eq (mul_comm _ _)
  have v := p.trans_le (level_upper j p)
  have s : level E j ≤ 1 := by
    rw [level,mul_comm]
    exact (le_div_iff₀ p).mp ((pow_le_pow_right₀ (by norm_num) u).trans l)
  have y : 0 < C := zero_lt_one.trans_le c
  calc
    _ ≤ Real.exp 2 * (W/(1/level E j)^5) :=
      mul_le_mul_of_nonneg_left (h _ ((one_le_div v).mpr s)) (Real.exp_pos _).le
    _ = (Real.exp 2 * W) * E^5 * 2^(5*j) := by
      rw [level,Nat.mul_comm 5 j,pow_mul]
      simp [div_eq_mul_inv,mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right w (by positivity))
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right j d)) (by positivity) (by positivity)

end
end TargetStressDecay

#print axioms TargetStressDecay.Read
#print axioms TargetStressDecay.Panel
#print axioms TargetStressDecay.high_level
#print axioms TargetStressDecay.above_of_panel
#print axioms TargetStressDecay.panel_of_long
