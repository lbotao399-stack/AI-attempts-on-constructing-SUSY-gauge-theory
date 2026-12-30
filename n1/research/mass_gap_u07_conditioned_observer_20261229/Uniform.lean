import PairObserver.Prices
import PairObserver.Compared

/-! The estimates remain valid with draw-dependent readings, labels and events of occupied subsets. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
open VacuumRank
variable (E : Resolution ι σ)
  {α : Type} [Fintype α] [DecidableEq α]
  {K : Matrix ι ι ℂ} {U : Matrix α ι ℂ} {J : Matrix α α ℂ}
  (x y : vec ι) {m : ℝ}
variable {γ : Type} [Fintype γ] [DecidableEq γ]
variable {H B : Matrix ι ι ℂ} {W : Matrix γ ι ℂ} {Z : Matrix ι γ ℂ}
  {u V : ℝ}
variable {L μ : Type} [DecidableEq L] [Fintype L] [Fintype μ]
  {p : Finset L → ℝ} {R : ℝ}
  {w : Finset L → μ → ℝ} (C : Catalog K p m R)

theorem pay_mono {a z a' z' t D Y : ℝ}
    (ha : 0 ≤ a) (hz : 0 ≤ z) (h : a ≤ a') (k : z ≤ z')
    (ht : 0 ≤ t) (hd : 0 ≤ D) (hy : 0 ≤ Y) :
    pay a z u V t D Y ≤ pay a' z' u V t D Y := by
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) (by positivity))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz k 2) (by positivity)) hy)

variable {v : Finset L → ℝ} {a z s : ℝ}

def sumSq (b : Bool) (p v : Finset L → ℝ) :=
  ∑ I ∈ classOfSize L b, p I * v I ^ 2

theorem Chart.uniform (Q : Chart E C H W Z u V w) (b : Bool)
    (h : 1+‖Z‖*hs W ≤ a) (k : ‖Z‖ ≤ z) (l : ‖x‖*‖y‖ ≤ s)
    (f : ∀ I ∈ classOfSize L b, 0 < p I →
      |v I| ≤ variation E (outside (residual H Z W) (C.cell I)) x y) :
    m * sumSq b p v ≤
    12 * s^2 * pay a z u V (m * total p b)
      (Fintype.card L * total p (!b)) (extras b w) := by
  have ht := mul_nonneg C.mass.le (total_pos C.pos b)
  have hd := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card L)) (total_pos C.pos (!b))
  have hw : 0 ≤ extras b w := sum_nonneg fun I _ => sum_nonneg fun j _ => Q.pos I j
  have hn : 0 ≤ 1 + ‖Z‖ * hs W := add_nonneg zero_le_one
    (mul_nonneg (norm_nonneg _) (hs_nonneg _))
  refine le_trans ?_ ((Chart.payment E x y C Q b).trans ?_)
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun I hi => ?_) C.mass.le
    rcases (C.pos I).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ e.le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (f I hi e) 2
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 2) (by positivity))
    (pay_mono hn (norm_nonneg _) h k ht hd hw) (by unfold pay; positivity) (by positivity)

#print axioms PairObserver.pay_mono
#print axioms PairObserver.sumSq
#print axioms PairObserver.Chart.uniform

end PairObserver
end
