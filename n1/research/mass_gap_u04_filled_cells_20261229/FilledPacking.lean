import XuGap.FilledBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Extracting a coefficient without a factorial loss

Working in an arbitrary normed additive group allows a ket, a
scalar, or a vector of contractions. Only the size of each term
enters. In particular, its sign need not be a product of signs of
its parts.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {Λ ι W : Type} [NormedAddCommGroup W]

theorem subsets (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ t ∈ s.powerset, ∏ i ∈ t, w i ≤ exp (∑ i ∈ s, w i) := by
  rw [← Finset.prod_one_add, exp_sum]
  refine Finset.prod_le_prod (fun i _ => add_nonneg zero_le_one (hw i)) ?_
  intro i _
  rw [add_comm]
  exact add_one_le_exp _

/-- Terms with repeated original labels vanish. The homogeneous
condition below is weaker and suffices for extraction. -/
def Terms (s : Finset ι) (x : ι → Entry Λ) (k : ℕ) (u : ℝ) (v : Finset ι → W) : Prop :=
  ∀ t ∈ s.powerset, v t ≠ 0 →
    (∑ i ∈ t, (x i).labels.card) = k ∧ ‖v t‖ ≤ u * ∏ i ∈ t, (x i).cost

variable {s : Finset ι} {x : ι → Entry Λ} {k : ℕ} {r u : ℝ} {v : Finset ι → W}

theorem Terms.weight (h : Terms s x k u v) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (t : Finset ι) (ht : t ∈ s.powerset) :
    r^k * ‖v t‖ ≤ u * ∏ i ∈ t, price r 0 (x i) := by
  by_cases hz : v t = 0
  · rw [hz, norm_zero, mul_zero]
    exact mul_nonneg hu (Finset.prod_nonneg fun i _ => price_nonneg hr 0 _)
  obtain ⟨hd,hv⟩ := h t ht hz
  refine (mul_le_mul_of_nonneg_left hv (pow_nonneg hr _)).trans_eq ?_
  simp only [price, zero_mul, exp_zero, mul_one, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hd]
  ring

theorem Terms.packing (h : Terms s x k u v) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    r^k * ‖∑ t ∈ s.powerset, v t‖ ≤ u * exp (∑ i ∈ s, price r 0 (x i)) := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hr k)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum <| h.weight hr hu).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (subsets s _ fun i => price_nonneg hr _ (x i)) hu

#print axioms XuGap.Filled.subsets
#print axioms XuGap.Filled.Terms
#print axioms XuGap.Filled.Terms.weight
#print axioms XuGap.Filled.Terms.packing

end XuGap.Filled
