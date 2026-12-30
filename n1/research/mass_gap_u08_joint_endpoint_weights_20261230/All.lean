import Endpoint.Mean
import Endpoint.Recovery

/-! Simultaneous recovery for a bounded joint observable. All partial tests use the same uncut denominator. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {ι : Type} [DecidableEq ι]
variable {β E : Type} [Fintype ι] [Fintype β]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (Y : (ι → β) → E) (f : (ι → Option β) → ℂ)
variable {m n o d R W : ℝ}

theorem price_all (t : β) (hm : 0 < m) (hn : 0 < n)
    (hs : ∀ s ∈ sublists ι,
      m * (price Y f t s ^ 2 / n) ≤ 2 * W^2 * (m*n + 2*d*R^2*o)) :
    m * (‖test Y f - f (fun _ => none) • ∑ z, Y z‖^2 / n) ≤
    2 * (((sublists ι).card : ℝ) * W)^2 * (m*n + 2*d*R^2*o) := by
  let M : ℝ := (sublists ι).card
  have q := summed_square Y f t
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right q hn.le) hm.le).trans ?_
  have h := mul_le_mul_of_nonneg_left (sum_le_sum hs) (show 0 ≤ M by unfold M; positivity)
  rw [← mul_sum,← sum_div,sum_const,nsmul_eq_mul] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · unfold M
    exact le_of_eq (by ring)
  unfold M
  ring

omit [Fintype β] in
/-- No two-variable difference estimate is needed for a two-position observable.
Control only its value relative to the origin, including on the two axes. -/
theorem origin (f : (Fin 2 → Option β) → ℂ) (z : Fin 2 → β)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₀ : ‖f (restrictZero z {0}) - f (fun _ => none)‖ ≤ a)
    (h₁ : ‖f (restrictZero z {1}) - f (fun _ => none)‖ ≤ b)
    (h : ‖f (restrictZero z {0,1}) - f (fun _ => none)‖ ≤ max a b) :
    ‖anchored f {0,1} z‖ ≤ 3 * (a + b) := by
  have e : anchored f {0,1} z =
      (f (restrictZero z {0,1}) - f (fun _ => none)) -
        (f (restrictZero z {0}) - f (fun _ => none)) -
        (f (restrictZero z {1}) - f (fun _ => none)) := by
    have y : restrictZero z ∅ = (fun _ => none) := by funext x; simp [restrictZero]
    rw [anchored,diff_step _ {1} (a:=0) (by simp),
      show ({1} : Finset (Fin 2)) = insert 1 ∅ from rfl,
      diff_step _ ∅ (a:=1) (by simp),diff_empty]
    rw [y,show ({0} : Finset (Fin 2)) = insert 0 ∅ from rfl]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add h h₀)) h₁).trans ?_)
  rcases le_total a b with l|l
  · rw [max_eq_right l]; linarith
  rw [max_eq_left l]; linarith

#print axioms Endpoint.price_all
#print axioms Endpoint.origin

end Endpoint
end
