import ConnectedGas.Region
import OccupiedCover.HitSum

/-! Retain the requested exponential on the full physical union, together with a fixed moment of the total incoming span. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {I : Type} (A : I → Finset (Site m)) (s : Site m)
    (b : ℕ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {R : ℝ}
    (budget : ∀ s (K : Finset I), (∀ i ∈ K, s ∈ A i) →
      ∑ i ∈ K, p i * Real.exp (coverNumber b (A i)) ≤ R)

variable {n j : ℕ} (w : Fin n → I) (cost : I → ℕ) {δ : ℝ}

theorem span_le {U : Type} (d : U → ℕ) (v : Finset U) :
    (∑ i ∈ v, (d i:ℝ)) + 1 ≤ ∏ i ∈ v, ((d i:ℝ) + 1) := by
  classical
  induction v using Finset.induction_on with
  | empty => simp
  | @insert i v hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    have nn : 0 ≤ (d i:ℝ) * ∑ x ∈ v, (d x:ℝ) := by positivity
    linarith

theorem article_nn (D : Finset (Site m)) (t : ℕ) (δ : ℝ) (j : ℕ) :
    0 ≤ article b j δ D t := by unfold article; positivity

theorem article_step (D : Finset (Site m)) (t : ℕ) (δ : ℝ) (j : ℕ) :
    article b j δ D t * Real.exp (coverNumber b D) = article b j (δ+1) D t := by
  rw [article,article,mul_right_comm,← Real.exp_add,add_mul,one_mul]

theorem article_union (conn : connected A s w) (hd : 0 ≤ δ) (j : ℕ) :
    article b j δ (carrier A w) (∑ i, cost (w i)) ≤
      ∏ i, article b j δ (A (w i)) (cost (w i)) := by
  simp only [article,Nat.cast_sum,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,
    Finset.prod_pow]
  apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by exact_mod_cast cover_join A s b w conn) hd)
  · exact pow_le_pow_left₀ (by positivity) (span_le (cost ∘ w) _) _

def enhanced (j : ℕ) (δ : ℝ) (i : I) := article b j δ (A i) (cost i) * p i

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.span_le
#print axioms XuGap.ConnectedGas.article_nn
#print axioms XuGap.ConnectedGas.article_step
#print axioms XuGap.ConnectedGas.article_union
#print axioms XuGap.ConnectedGas.enhanced
