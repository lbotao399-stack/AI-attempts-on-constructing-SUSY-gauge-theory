import XuGap.WardDefectChoose
import XuGap.WardGramFilter
import Mathlib.Topology.Algebra.Monoid

/-!
# Optimize a clipping inequality at one ordered level

If the optimizing level is zero, cancel at positive levels first.
The resulting limit has no quotient.
-/

noncomputable section
open Finset Filter
open scoped Topology BigOperators
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℝ) (u : Finset I)

def raised (b : ℝ) := b ^ u.card * ∏ i ∈ uᶜ, f i

theorem split_levels (t : ℝ) (hl : ∀ i ∈ u, f i ≤ t) :
    (∏ i, max t (f i)) = t ^ u.card * ∏ i ∈ uᶜ, max t (f i) := by
  rw [← prod_mul_prod_compl u,← prod_const]
  congr 1
  exact prod_congr rfl (fun i hi => max_eq_left (hl i hi))

theorem on_cut (t : ℝ) (hl : ∀ i ∈ u, f i ≤ t) (hr : ∀ i ∈ uᶜ, t ≤ f i) :
    (∏ i, max t (f i)) = raised f u t := by
  rw [split_levels f u t hl,raised]
  congr 1
  exact prod_congr rfl (fun i hi => max_eq_right (hr i hi))

theorem cancel_cut {l t a z : ℝ} (hl : 0 ≤ l) (ht : l ≤ t)
    (hs : ∀ i ∈ u, f i ≤ t) (hr : ∀ i ∈ uᶜ, t ≤ f i)
    (h : ∀ x : ℝ, 0 < x → l ≤ x → x ^ u.card * z ≤ a * ∏ i, max x (f i)) :
    z ≤ a * ∏ i ∈ uᶜ, f i := by
  have hc : Continuous (fun x : ℝ => a * ∏ i ∈ uᶜ, max x (f i)) :=
    continuous_const.mul (continuous_finset_prod _ (fun _ _ => continuous_id.max continuous_const))
  have he : (∏ i ∈ uᶜ, max t (f i)) = ∏ i ∈ uᶜ, f i :=
    prod_congr rfl (fun i hi => max_eq_right (hr i hi))
  rw [← he]
  apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi t) (x := t))
  filter_upwards [self_mem_nhdsWithin] with x hx
  have htx : t < x := hx
  have hx' := lt_of_le_of_lt (hl.trans ht) htx
  have h₁ := h x hx' (ht.trans htx.le)
  rw [split_levels f u x (fun i hi => (hs i hi).trans htx.le),mul_left_comm a] at h₁
  exact le_of_mul_le_mul_left h₁ (pow_pos hx' _)

#print axioms XuGap.WardDefect.raised
#print axioms XuGap.WardDefect.split_levels
#print axioms XuGap.WardDefect.on_cut
#print axioms XuGap.WardDefect.cancel_cut

end XuGap.WardDefect
