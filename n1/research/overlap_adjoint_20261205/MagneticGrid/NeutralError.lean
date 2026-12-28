import NeutralTaylor

/-!
# Two exact finite tests of the perturbed matrix
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Op Config Site)
variable {n : ℕ} [NeZero n] {F M : Op n} {ε B δ : ℝ} {k : ℕ}

def moved (F : Op n) (ε : ℝ) (k : ℕ) (B : ℝ) : Prop :=
  ∀ u, ‖bandDirac F u - word k (seam (reference ε n)) (asSite u)‖ ≤
    B*(n:ℝ)⁻¹^2*‖u‖

theorem unit_opposite (j : Fin 2) :
    ‖sample n (oppositeColumn j)‖ = 1 := by
  have h := neutral_gram (n:=n) (otherAxis j) (otherAxis j)
  rw [if_pos rfl,inner_self_eq_norm_sq_to_K] at h
  have a : ‖sample n (oppositeColumn j)‖^2 = (1:ℝ) := by
    rw [←Complex.ofReal_inj,Complex.ofReal_pow,Complex.ofReal_one]
    exact h
  nlinarith [norm_nonneg (sample n (oppositeColumn j))]

def reader (n : ℕ) (i : Fin 2) := sample n (preferred (readingColumn i))
def initial (n : ℕ) (i : Fin 2) := sample n (oppositeColumn i)

omit [NeZero n] in
theorem reader_in (n : ℕ) (i : Fin 2) : reader n i ∈ trialPlus n :=
  subset_span (Set.mem_range_self (readingColumn i))

theorem readers_norm :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ i : Fin 2,
      1/2 ≤ ‖⟪reader n i,reader n i⟫_ℂ‖ ∧ ‖reader n i‖ ≤ 2 := by
  obtain ⟨N,h⟩ := common_gram preferred_gram
  refine ⟨N,?_⟩
  intro n _ ge i
  obtain ⟨r,hr,hs,g⟩ := h n ge
  refine ⟨?_,one_column g hr (readingColumn i)⟩
  have hc : Fintype.card Preferred = 6 := by simp [Preferred,Residue]
  rw [hc] at hs
  have p := g (readingColumn i) (readingColumn i)
  rw [if_pos rfl] at p
  have a := split_norm 1 ⟪reader n i,reader n i⟫_ℂ
  rw [norm_one] at a
  change ‖1 - ⟪reader n i,reader n i⟫_ℂ‖ ≤ r at p
  norm_num at hs
  linarith only [a,p,hs]

theorem response_error (B ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∀ (F : Op n) (k : ℕ), moved F ε k |B| → ∀ j,
      (n:ℝ)*‖bandDirac F (initial n j) - signal n ε • sample n (neutralResponse j)‖ ≤ ε/32 := by
  obtain ⟨C,hc,t⟩ := response_taylor ε
  obtain ⟨N,g⟩ := exists_nat_gt (32*(|B|+C)/ε)
  refine ⟨N,?_⟩
  intro n _ ge F k cmp j
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h := cmp (initial n j)
  rw [initial,unit_opposite,mul_one] at h
  have d := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h (t n k j))
  refine (mul_le_mul_of_nonneg_left d hn.le).trans ?_
  have a := (div_lt_iff₀ he).mp (g.trans_le (Nat.cast_le.mpr ge))
  rw [←add_mul,←mul_assoc,mul_comm (n:ℝ),mul_assoc,inv_pow,
    show (n:ℝ)*((n:ℝ)^2)⁻¹=(n:ℝ)⁻¹ by field_simp; ring,←div_eq_mul_inv,
    div_le_div_iff₀ hn (by norm_num)]
  linarith only [a]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.unit_opposite
#print axioms XuGap.MagneticGrid.reader_in
#print axioms XuGap.MagneticGrid.readers_norm
#print axioms XuGap.MagneticGrid.response_error
