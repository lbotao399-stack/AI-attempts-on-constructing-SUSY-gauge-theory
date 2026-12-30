import XuGap.WardDeflatedExpansion

/-!
# Recover any initial degree interval by finite evaluation
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

omit [DecidableEq I] in
theorem probe_recover (x : I → ℝ) (d : I → ℕ) (N q : ℕ) (hd : ∀ u, d u ≤ N) :
    (∑ i : Fin (N+1), weight 1 q i * ∑ u, node 1 i ^ d u * x u) =
      ∑ u, if d u ≤ q then x u else 0 := by
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul,weight_degree 1 q (by decide) (hd u)]
  split <;> simp

theorem scaled_recover (q : ℕ) :
    (∑ i : Fin (Fintype.card I+1+1), weight 1 (q+1) i * (node 1 i * series x (node 1 i))) =
      totalThrough x q := by
  have e (t : ℝ) : t * series x t = ∑ u : Finset I, t^(u.card+1) * item x u := by
    rw [polynomial_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [pow_succ',mul_assoc]
  simp_rw [e]
  rw [probe_recover (item x) (fun u => u.card+1) (Fintype.card I+1) (q+1)
    (fun u => Nat.add_le_add_right (Finset.card_le_univ _) _)]
  simp [totalThrough]

#print axioms XuGap.WardDeflated.probe_recover
#print axioms XuGap.WardDeflated.scaled_recover

end XuGap.WardDeflated
