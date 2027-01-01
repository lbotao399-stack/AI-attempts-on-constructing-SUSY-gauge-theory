import ExactContacts.Pairing

/-! # Exact selection rules for the four axial return factors -/

noncomputable section
open LatticeGap LatticeDag.Symmetry SectorGap.LocalOrder SectorGap.LocalOrder.Blocks
namespace ExactContacts

theorem real_return (k a b : ℕ) :
    star (returns k a b) = returns k a b := by
  induction k generalizing a b with
  | zero => rw [returns]; split <;> simp
  | succ k ih => simp [returns,ih]

theorem odd_return (k a b : ℕ) (e : Odd (k+a+b)) : returns k a b = 0 := by
  induction k generalizing a b with
  | zero =>
    obtain ⟨m,p⟩ := e
    rw [returns,if_neg (show a ≠ b by omega)]
  | succ k ih =>
    obtain ⟨m,p⟩ := e
    rw [returns,ih _ _ ⟨m,by omega⟩,ih _ _ ⟨m,by omega⟩,sub_zero,mul_zero]

theorem sign_count (a b : ℕ) (h : ¬Odd (a+b)) :
    (-1 : ℂ)^a = (-1 : ℂ)^b := by
  rw [Nat.odd_iff] at h
  rw [show (-1 : ℂ) ^ a = (-1 : ℂ) ^ (a%2) by
    conv => lhs; rw [← Nat.mod_add_div a 2, pow_add,pow_mul]
    norm_num, show (-1 : ℂ) ^ b = (-1 : ℂ) ^ (b%2) by
    conv => lhs; rw [← Nat.mod_add_div b 2, pow_add,pow_mul]
    norm_num,show a % 2 = b % 2 by omega]

theorem symmetric_block (a b : ℕ) : block a b = block b a := by
  rw [block,block,Nat.add_comm b]
  by_cases h : Odd (a+b)
  · rw [odd_return _ 0 0 (by simpa using h),mul_zero,mul_zero]
  rw [sign_count a b h]

theorem real_kernel (d e : Dirs) : star (Blocks.kernel d e) = Blocks.kernel d e := by
  simp [Blocks.kernel,axes,block,star_mul',real_return]

theorem symmetric_kernel (d e : Dirs) : Blocks.kernel d e = Blocks.kernel e d := by
  unfold Blocks.kernel
  congr 2
  funext μ
  exact symmetric_block ..

theorem zero_axis (d e : Dirs) (μ : Fin 4) (h : Odd (d.count μ + e.count μ)) :
    Blocks.kernel d e = 0 := by
  unfold Blocks.kernel
  apply List.prod_eq_zero
  apply List.mem_map.mpr
  refine ⟨μ,by fin_cases μ <;> decide,?_⟩
  simp only [block,odd_return _ 0 0 (by simpa using h),mul_zero]

theorem pair_sign (d e : Dirs) (μ : Fin 4) :
    sign μ d * sign μ e * Blocks.kernel d e = Blocks.kernel d e := by
  by_cases h : Odd (d.count μ + e.count μ)
  · rw [zero_axis d e μ h,mul_zero]
  have p : sign μ d = sign μ e := sign_count _ _ h
  rw [p,sign_sq,one_mul]

end ExactContacts
