import XuGap.WardDefectEnergy
import Mathlib.Analysis.Matrix

/-!
# Distance to the set of low-rank matrices in the Hilbert–Schmidt norm
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

def rankCost (k : ℕ) := 1 + (Metric.infDist A {Y : Matrix I I ℂ | Y.rank ≤ k}) ^ 2

omit [DecidableEq I] in
theorem norm_square : ‖A‖ ^ 2 = energy A := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  rw [Real.sq_sqrt (by positivity),energy_eq]

omit [DecidableEq I] in
theorem rankCost_cont (k : ℕ) :
    Continuous (fun M : Matrix I I ℂ => rankCost M k) :=
  continuous_const.add ((Metric.continuous_infDist_pt _).pow _)

omit [DecidableEq I] in
theorem rankCost_one (k : ℕ) : 1 ≤ rankCost A k :=
  le_add_of_nonneg_right (sq_nonneg _)

omit [DecidableEq I] in
theorem rankCost_le {Y : Matrix I I ℂ} {k : ℕ} (hy : Y.rank ≤ k) :
    rankCost A k ≤ 1 + energy (A-Y) := by
  rw [rankCost,← norm_square,← dist_eq_norm]
  exact add_le_add_left (pow_le_pow_left₀ Metric.infDist_nonneg
    (Metric.infDist_le_dist_of_mem (show Y ∈ {Y : Matrix I I ℂ | Y.rank ≤ k} from hy)) _) _

omit [DecidableEq I] in
theorem le_rankCost {k : ℕ} {c : ℝ}
    (hy : ∀ Y : Matrix I I ℂ, Y.rank ≤ k → c ≤ 1 + energy (A-Y)) :
    c ≤ rankCost A k := by
  have hn : Set.Nonempty {Y : Matrix I I ℂ | Y.rank ≤ k} :=
    ⟨0,by simp⟩
  have ht : Real.sqrt (c-1) ≤ Metric.infDist A {Y : Matrix I I ℂ | Y.rank ≤ k} := by
    refine (Metric.le_infDist hn).mpr fun Y h => ?_
    rw [Real.sqrt_le_iff,dist_eq_norm,norm_square]
    exact ⟨norm_nonneg _,by linarith [hy Y h]⟩
  rw [Real.sqrt_le_iff] at ht
  unfold rankCost
  linarith [ht.2]

#print axioms XuGap.WardDeflated.rankCost
#print axioms XuGap.WardDeflated.norm_square
#print axioms XuGap.WardDeflated.rankCost_cont
#print axioms XuGap.WardDeflated.rankCost_one
#print axioms XuGap.WardDeflated.rankCost_le
#print axioms XuGap.WardDeflated.le_rankCost

end XuGap.WardDeflated
