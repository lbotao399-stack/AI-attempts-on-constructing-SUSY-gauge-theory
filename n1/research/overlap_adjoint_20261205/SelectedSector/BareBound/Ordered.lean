import BareBound.MatrixEntry

/-! Direct bound before dividing by the partition. Each uncontracted slot has its own majorant. The original factorial counts and parity exclusions are kept. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} (H : Op n)

open Finset

theorem product_le {k : ℕ} (f : Fin k → ℂ) (B : Fin k → ℝ)
    (h : ∀ i, ‖f i‖ ≤ B i) : ‖∏ i, f i‖ ≤ ∏ i, B i := by
  rw [norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i)

theorem ordered {N k : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {F : Fin k → Fin N → ℂ} {C : ℝ} {B : Fin k → ℝ} (hc : 0 ≤ C) (hb : ∀ i, 0 ≤ B i)
    (a : ∀ i j, ‖A i j‖ ≤ C) (f : ∀ i j, ‖F i j‖ ≤ B i) :
    ‖orderedWord N k A F‖ ≤
      N.factorial * ((∏ i, B i)*C^((N-k)/2)) / (2^((N-k)/2) * ((N-k)/2).factorial) := by
  have t := prod_nonneg (s:=univ) (fun i _ => hb i)
  by_cases z : N = 0
  · subst N
    by_cases h : k = 0
    · subst k
      simp [orderedWord]
    simp [orderedWord,h]
    positivity
  by_cases e : k ≤ N ∧ (N-k)%2 = 0
  · simp only [orderedWord,dif_neg z,if_pos e,norm_div,norm_mul,norm_pow,Complex.norm_ofNat,
      Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans (norm_sum_le_of_le _ (n:=fun _ => (∏ i, B i)*C^((N-k)/2)) ?_)
    · simp [Fintype.card_perm]
    intro π _
    rw [norm_mul,norm_mul,coefficient,one_mul]
    refine mul_le_mul (product_le _ _ (fun i => f i _)) ?_ (norm_nonneg _) t
    simpa using product_le _ (fun _ : Fin ((N-k)/2) => C) (fun _ => a _ _)
  simp only [orderedWord,dif_neg z,if_neg e,norm_zero]
  positivity

end
end XuGap.BareBound
#print axioms XuGap.BareBound.product_le
#print axioms XuGap.BareBound.ordered
