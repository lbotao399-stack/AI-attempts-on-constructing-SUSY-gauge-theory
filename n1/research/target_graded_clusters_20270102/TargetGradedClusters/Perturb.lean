import TargetGradedClusters.Weights

/-! Telescope one whole signed factor at a time. The other groups only use the fixed-window bounds. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {w : J → ℝ} {K L : ℝ} {F G : Table J}
variable [Fintype J]
def block (J : Type*) [Fintype J] (K : ℝ) (n : ℕ) := (cost J * (K+1))^n

theorem powers_bound (q : ∀ i, 0 ≤ w i) (l : 0 ≤ K) (h : Bound w K F) (n : ℕ) :
    Bound w (block J K n) (power p F n) := by
  induction n with
  | zero => simpa [power,block] using (Bound.unit q)
  | succ n ih =>
    rw [power]
    refine (h.mul p ih).raise q ?_
    rw [block,block,pow_succ']
    have := cost_nonneg J
    gcongr
    linarith

theorem powers_diff (q : ∀ i, 0 ≤ w i) (l : 0 ≤ K) (v : 0 ≤ L)
    (h : Bound w K F) (k : Bound w K G) (e : Bound w L (F-G)) (n : ℕ) :
    Bound w (block J K n * L) (power p F n - power p G n) := by
  induction n with
  | zero =>
    simp only [power,sub_self,block,pow_zero,one_mul]
    exact (Bound.zero w).raise q v
  | succ n ih =>
    have s := (e.mul p (powers_bound p q l h n)).add (k.mul p ih)
    rw [sub_conv,conv_sub] at s
    rw [power,power]
    have r : conv p F (power p F n) - conv p G (power p G n) =
        conv p F (power p F n) - conv p G (power p F n) +
        (conv p G (power p F n) - conv p G (power p G n)) := by abel
    rw [r]
    refine s.raise q (le_of_eq ?_)
    unfold block
    rw [pow_succ]
    ring

end
end TargetGradedClusters

#print axioms TargetGradedClusters.block
#print axioms TargetGradedClusters.powers_bound
#print axioms TargetGradedClusters.powers_diff
