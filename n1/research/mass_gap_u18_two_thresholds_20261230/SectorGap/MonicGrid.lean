import SectorGap.Multiplier

/-!
# A finite, deterministic witness for a monic polynomial

The finite difference of order n of the product of n monic
linear factors is the constant n! h^n. Hence some one of the n+1
equally spaced values is large. No separation of the roots is used.
-/

noncomputable section
namespace SectorGap.MonicGrid

def diff (h : ℂ) : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0,f,x => f x
  | n+1,f,x => diff h n f (x+h) - diff h n f x

theorem affine (h a : ℂ) (f : ℂ → ℂ) (n : ℕ) (x : ℂ) :
    diff h (n+1) (fun z => (z-a) * f z) x =
      (x-a) * diff h (n+1) f x + (n+1:ℂ) * h * diff h n f (x+h) := by
  induction n generalizing x with
  | zero => simp [diff]; ring
  | succ n ih =>
    rw [diff,ih (x+h),ih x]
    simp only [diff]
    push_cast
    ring

def monic {n : ℕ} (a : Fin n → ℂ) (x : ℂ) := ∏ i, (x - a i)

theorem leading (h : ℂ) {n : ℕ} (a : Fin n → ℂ) (x : ℂ) :
    diff h n (monic a) x = (n.factorial : ℂ) * h^n := by
  induction n generalizing x with
  | zero => simp [diff,monic]
  | succ n ih =>
    let b (i : Fin n) := a i.succ
    have id : monic a = fun z => (z-a 0) * monic b z := by
      funext z
      exact Fin.prod_univ_succ (fun i => z - a i)
    rw [id,affine,diff,ih b (x+h),ih b x,
      Nat.factorial_succ,pow_succ]
    push_cast
    ring

theorem find (f : ℂ → ℂ) (h : ℂ) (n : ℕ) (x : ℂ) :
    ∃ k ≤ n, ‖diff h n f x‖ ≤ (2:ℝ)^n * ‖f (x + k * h)‖ := by
  induction n generalizing x with
  | zero => exact ⟨0,le_rfl,by simp [diff]⟩
  | succ n ih =>
    rw [diff,pow_succ]
    have t := norm_sub_le (diff h n f (x+h)) (diff h n f x)
    rcases le_total ‖diff h n f (x+h)‖ ‖diff h n f x‖ with b|b
    · obtain ⟨k,hk,p⟩ := ih x
      exact ⟨k,Nat.le_succ_of_le hk,by linarith⟩
    · obtain ⟨k,hk,p⟩ := ih (x+h)
      refine ⟨k+1,Nat.succ_le_succ hk,?_⟩
      rw [Nat.cast_add,Nat.cast_one,show x + ((k:ℂ)+1) * h = x+h+k*h by ring]
      linarith

theorem sample (h : ℝ) {n : ℕ} (a : Fin n → ℂ) :
    ∃ k ≤ n, (n.factorial : ℝ) * |h|^n ≤ (2:ℝ)^n * ‖monic a ((k:ℂ)*h)‖ := by
  obtain ⟨k,hk,b⟩ := find (monic a) h n 0
  rw [leading,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,zero_add] at b
  exact ⟨k,hk,b⟩

/-- One nonnegative grid, including n=0. -/
theorem grid {n : ℕ} (a : Fin n → ℂ) :
    ∃ k ≤ n, (Real.exp (-1) / 32)^n ≤ ‖monic a ((k:ℝ) / (16 * (n:ℝ)) : ℝ)‖ := by
  by_cases zero : n = 0
  · subst n
    exact ⟨0,le_rfl,by simp [monic]⟩
  let h := 1 / (16 * (n:ℝ))
  have p : 0 < (n:ℝ) := by positivity
  have hp : 0 < h := by unfold h; positivity
  obtain ⟨k,hk,b⟩ := sample h a
  have eq : ((k:ℝ) / (16 * (n:ℝ)) : ℝ) = k * h := by unfold h; ring
  refine ⟨k,hk,?_⟩
  rw [eq,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [abs_of_pos hp] at b
  have fac : (n:ℝ)^n * Real.exp (-1)^n ≤ (n.factorial:ℝ) := by
    have w := Real.pow_div_factorial_le_exp n p.le n
    rw [← Real.exp_nat_mul,show (n:ℝ) * -1 = -(n:ℝ) by ring,Real.exp_neg,← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))] at w
    linarith
  apply (mul_le_mul_iff_of_pos_left (by positivity : (0:ℝ) < 2^n)).mp
  apply le_trans _ b
  apply le_trans _ (mul_le_mul_of_nonneg_right fac (pow_nonneg hp.le n))
  rw [← mul_pow,← mul_pow,← mul_pow]
  have q : 2 * (Real.exp (-1) / 32) = (n:ℝ) * Real.exp (-1) * h := by
    unfold h
    field_simp
    ring
  rw [q]

end SectorGap.MonicGrid

#print axioms SectorGap.MonicGrid.affine
#print axioms SectorGap.MonicGrid.leading
#print axioms SectorGap.MonicGrid.find
#print axioms SectorGap.MonicGrid.sample
#print axioms SectorGap.MonicGrid.grid
