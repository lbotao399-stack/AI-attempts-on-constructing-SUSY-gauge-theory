import XuGap.WardDeflatedEstimator

/-!
# A deterministic upper bound on a path contribution even at a tied pivot
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def summand (q : ℕ) (p : Path I q) := probability A q p * estimate A q p

theorem summand_nn (q : ℕ) (p : Path I q) : 0 ≤ summand A q p :=
  mul_nonneg (probability_nn _ _ _) (estimate_pos _ _ _).le

theorem estimate_le (q : ℕ) (p : Path I q) : estimate A q p ≤ stepCost A ^ q :=
  (Real.rpow_le_self_of_one_le ((rankProduct_ge A q).trans (path_lower A q p))
    (by norm_num : (8:ℝ)⁻¹ ≤ 1)).trans (record_upper A q p)

theorem probability_le (q : ℕ) (p : Path I q) : probability A q p ≤ 1 :=
  (Finset.single_le_sum (f := probability A q) (fun u _ => probability_nn A q u)
    (Finset.mem_univ p)).trans_eq (probability_sum A q)

theorem summand_le (q : ℕ) (p : Path I (q+1)) :
    summand A (q+1) p ≤ chance A (p 0) * stepCost A ^ (q+1) := by
  apply mul_le_mul _ (estimate_le A _ _) (estimate_pos _ _ _).le (chance_nn _ _)
  rw [probability]
  exact mul_le_of_le_one_right (chance_nn _ _) (probability_le _ _ _)

theorem summand_succ (q : ℕ) (p : Path I (q+1)) :
    summand A (q+1) p = chance A (p 0) * stepCost A ^ ((8:ℝ)⁻¹) *
      summand (advance A (p 0)) q (Fin.tail p) := by
  rw [summand,probability,estimate,record,
    Real.mul_rpow (stepCost_pos _).le (record_pos _ _ _).le,summand,estimate]
  ring

#print axioms XuGap.WardDeflated.summand
#print axioms XuGap.WardDeflated.summand_nn
#print axioms XuGap.WardDeflated.estimate_le
#print axioms XuGap.WardDeflated.probability_le
#print axioms XuGap.WardDeflated.summand_le
#print axioms XuGap.WardDeflated.summand_succ

end XuGap.WardDeflated
