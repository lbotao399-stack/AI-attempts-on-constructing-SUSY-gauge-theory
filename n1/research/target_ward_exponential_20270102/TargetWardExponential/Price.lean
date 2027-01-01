import TargetWardExponential.Separated

/-! Fixed-list cost of the numerical substitution and of its perturbation. All constants are independent of the measured argument and of the cutoff. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable [Fintype J]
variable {w : J → ℝ} {K L : ℝ} {F G : Table J}

def price (J : Type*) [Fintype J] (K : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => price J K n + ‖invFac (n+1)‖ * block J K (n+1)

theorem polynomial_bound (q : ∀ i, 0 ≤ w i) (l : 0 ≤ K) (h : Bound w K F) (n : ℕ) :
    Bound w (price J K n) (poly p F n) := by
  induction n with
  | zero => exact Bound.unit q
  | succ n ih => exact ih.add ((powers_bound p q l h _).scale _)

theorem polynomial_difference (q : ∀ i, 0 ≤ w i) (l : 0 ≤ K) (v : 0 ≤ L)
    (h : Bound w K F) (k : Bound w K G) (e : Bound w L (F-G)) (n : ℕ) :
    Bound w (price J K n * L) (poly p F n - poly p G n) := by
  induction n with
  | zero =>
    rw [poly,poly,sub_self,price,one_mul]
    exact (Bound.zero _).raise q v
  | succ n ih =>
    rw [poly,poly,add_sub_add_comm,← smul_sub,price,add_mul,mul_assoc ‖_‖]
    exact ih.add ((powers_diff p q l v h k e _).scale _)

theorem truncated (q : ∀ i, 0 ≤ w i) (l : 0 ≤ K) (h : Bound w K F) (a : Clustered F) :
    Bound w (price J K (Fintype.card J / 2)) (expTable p F) := by
  intro s
  have t := card_le_univ s
  rw [expTable,half p a s _ (by omega),
    ← half p a s (Fintype.card J / 2) (by omega)]
  exact polynomial_bound p q l h _ _

theorem changed_bound (q : ∀ i, 0 ≤ w i) (l : 0 ≤ K) (h : Bound w K F)
    (a : Clustered F) (b : Bound w L G) :
    Bound w (cost J * price J K (Fintype.card J / 2) * L) (changeBy p F G) := by
  have e : Bound w K (-F) := fun s => by simpa using h s
  exact Bound.mul p (truncated p q l e (clustered_neg a)) b

end
end TargetWardExponential

#print axioms TargetWardExponential.price
#print axioms TargetWardExponential.polynomial_bound
#print axioms TargetWardExponential.polynomial_difference
#print axioms TargetWardExponential.truncated
#print axioms TargetWardExponential.changed_bound
