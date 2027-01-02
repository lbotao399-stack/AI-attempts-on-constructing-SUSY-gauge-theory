import InteriorJets.Scale

/-! One loss fixed before choosing the field space, number of blocks, nesting geometry or radius. At order zero the profile remains in the unit interval. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff

theorem power_budget {C D : ℝ} {k K : ℕ} (c : 1 ≤ C) (d : 0 ≤ D)
    (nz : k ≠ 0) (hk : k ≤ K) :
    (k.factorial:ℝ) * C * D^k ≤ ((K.factorial:ℝ)*C*D)^k := by
  rw [mul_pow]
  have h : (k.factorial:ℝ) ≤ K.factorial := by exact_mod_cast Nat.factorial_le hk
  have e : 1 ≤ (K.factorial:ℝ) * C :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos K) c
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg d k)
  exact (mul_le_mul_of_nonneg_right h (zero_le_one.trans c)).trans (le_self_pow₀ e nz)

theorem uniform (χ : Type) [Fintype χ] (K : ℕ) {a b : ℝ} (lt : a^2 < b^2) :
    ∃ H : ℝ, 1 ≤ H ∧
    ∀ {ι E J : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (coord : J × χ ↪ ι) (j : J) {R D : ℝ}, 0 < R → 0 ≤ D →
      ∀ (Z : E → ι → ℝ) (x : E), ContDiff ℝ K Z →
        (∀ k : ℕ, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k Z x‖ ≤ R * D^k) →
        ∀ k ≤ K, ‖iteratedFDeriv ℝ k (fun y => radial coord (a*R) (b*R) j (Z y)) x‖ ≤
          (H*D)^k := by
  obtain ⟨C,c,ev⟩ := finite_orders lt χ K
  refine ⟨K.factorial*C,one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos K) c,?_⟩
  intro ι E J _ _ _ coord j R D pr hd Z x dz bz k hk
  by_cases zero : k = 0
  · subst k
    have v := radial_range (A := a*R) (B := b*R) coord j (Z x)
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg v.1,pow_zero]
    exact v.2
  exact (cutoff_price coord j pr Z x dz bz ev k hk).trans (power_budget c hd zero hk)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.power_budget
#print axioms XuGap.InteriorJets.uniform
