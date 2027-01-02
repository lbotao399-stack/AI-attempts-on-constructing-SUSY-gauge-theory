import AxialCopies.Lower

/-! One delayed scale for a fixed finite family of rooted templates. Each denominator uses the analytic radius of that template, before the period, flags or paths are chosen. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open PatchGap (Bond price flipCost curlCost)
open PhysicalWindows (delay lower)
variable {S T I : Type} [Fintype S] [Fintype T] [Fintype I]
    {B F C R l : ℕ} {k t δ : ℝ} {b : Bond S T I} {s : Finset (Bond S T I)}

def demand (F C : ℕ) (b : Bond S T I) :=
  |b.cost F C| + price (max F C) / (b.estimate (max F C)).radius

def ceiling (F C : ℕ) (s : Finset (Bond S T I)) :=
  flipCost + |curlCost| + ∑ b ∈ s, demand F C b

theorem demand_nn (b : Bond S T I) : 0 ≤ demand F C b :=
  add_nonneg (abs_nonneg _) (div_nonneg (PatchGap.price_nn _) (b.estimate _).pos.le)

theorem ceiling_flip : flipCost ≤ ceiling F C s :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => demand_nn b))

theorem ceiling_curl : curlCost ≤ ceiling F C s :=
  ((le_abs_self _).trans (le_add_of_nonneg_left (zero_le_one.trans PatchGap.flip_le))).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => demand_nn b))

theorem ceiling_nn : 0 ≤ ceiling F C s :=
  (zero_le_one.trans PatchGap.flip_le).trans ceiling_flip

theorem ceiling_demand (h : b ∈ s) : demand F C b ≤ ceiling F C s := by
  unfold ceiling
  refine (Finset.single_le_sum (s := s) (f := demand F C) (fun i _ => demand_nn i) h).trans ?_
  exact le_add_of_nonneg_left (add_nonneg (zero_le_one.trans PatchGap.flip_le) (abs_nonneg _))

theorem ceiling_cost (h : b ∈ s) : b.cost F C ≤ ceiling F C s :=
  ((le_abs_self _).trans (le_add_of_nonneg_right
    (div_nonneg (PatchGap.price_nn _) (b.estimate _).pos.le))).trans (ceiling_demand h)

theorem ceiling_price (h : b ∈ s) :
    price (max F C) / (b.estimate (max F C)).radius ≤ ceiling F C s :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (ceiling_demand h)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.demand
#print axioms XuGap.AxialCopies.ceiling
#print axioms XuGap.AxialCopies.demand_nn
#print axioms XuGap.AxialCopies.ceiling_flip
#print axioms XuGap.AxialCopies.ceiling_curl
#print axioms XuGap.AxialCopies.ceiling_nn
#print axioms XuGap.AxialCopies.ceiling_demand
#print axioms XuGap.AxialCopies.ceiling_cost
#print axioms XuGap.AxialCopies.ceiling_price
