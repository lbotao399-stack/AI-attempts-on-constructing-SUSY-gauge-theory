import BalanceDerivative

/-!
# Alternating curl improvement has zero divergence
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem swap_lc (i j k l : Fin 4) : lc i j k l = -lc k j i l := by
  let a := Matrix.of fun m n : Fin 4 => if ![i,j,k,l] m = n then (1 : ℂ) else 0
  have q : (Matrix.of fun m n : Fin 4 => if ![k,j,i,l] m = n then (1 : ℂ) else 0) =
      a.submatrix (Equiv.swap 0 2) id := by
    ext m n
    fin_cases m <;> rfl
  unfold lc
  rw [q, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (0:Fin 4) ≠ 2)]
  simp [a]

theorem third_div (s : Seed T) (ν : Fin 4) :
    ∑ μ, T.der μ (T.C3 μ ν) = 0 := by
  let x (μ ρ σ : Fin 4) := lc μ ν ρ σ • T.der μ (T.der ρ (T.R σ))
  have alt (μ ρ σ) : x μ ρ σ = - x ρ μ σ := by
    unfold x
    rw [commuting_der s μ ρ, swap_lc μ ν ρ, neg_smul]
  have eq : (∑ μ, ∑ ρ, ∑ σ, x μ ρ σ) = -∑ μ, ∑ ρ, ∑ σ, x μ ρ σ := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun σ _ => alt μ ρ σ
  have e := eq_neg_iff_add_eq_zero.mp eq
  rw [← two_smul ℂ] at e
  simpa only [C3, map_sum, map_smul, x] using
    (smul_eq_zero.mp e).resolve_left (by norm_num)

#print axioms CurrentBalance.swap_lc
#print axioms CurrentBalance.third_div
end CurrentBalance
