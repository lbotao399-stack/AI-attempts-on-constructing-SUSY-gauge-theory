import XuGap.QuartetMassTest
import XuGap.FixedProfilePair

/-!
# The changing-cutoff criterion with the actual denominator

The tests are evaluated on each actual side length. Only the
finite index set and the relation of excluded pairs are fixed.
All scalar and concentration estimates remain explicit hypotheses.
-/

noncomputable section
open Finset Filter Topology
namespace XuGap

variable {I α : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {bad : I → Finset I} {p : Filter α}
    {N : α → ℕ} [∀ a, NeZero (N a)] {β r : α → ℝ}
    {f : ∀ a, I → BoxSite (N a) → ℝ} {c δ : ℝ} (b : PairBoundary)

def PairBoundary.cutPair {m : α → ℕ} [∀ a, NeZero (m a)]
    (tests : ∀ a, I → BoxSite (m a) → ℝ) (coupling scale : α → ℝ)
    (a : α) (i j : I) :=
  b.pairMean (coupling a) (scale a • tests a i) (scale a • tests a j)

theorem PairBoundary.eventual_pair_lower
    (hd : δ < 1)
    (ht : ∀ᶠ a in p, Even (N a) ∧ TestPartition (f a) ∧
      ∀ i j, j ∉ bad i → ∀ x, f a i x * f a j x = 0)
    (hw : ∀ᶠ a in p, c ≤ b.scaledMass (N a) (β a) (r a))
    (hl : ∀ᶠ a in p, b.lostMass (β a) bad (f a) ≤ δ * b.fourMass (N a) (β a)) :
    ∀ᶠ a in p, 2*(1-δ)*c ≤ outsidePairs bad (b.cutPair f β r a) := by
  filter_upwards [ht,hw,hl] with a ha he hq
  have hx := b.scaled_bounds (β a) ha.1 ha.2.1 ha.2.2 (r a) hq
  exact (mul_le_mul_of_nonneg_left he
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hd.le))).trans hx.1

variable [p.NeBot]

theorem PairBoundary.frequent_pair (hc : 0 < c) (hd : δ < 1)
    (ht : ∀ᶠ a in p, Even (N a) ∧ TestPartition (f a) ∧
      ∀ i j, j ∉ bad i → ∀ x, f a i x * f a j x = 0)
    (hw : ∀ᶠ a in p, c ≤ b.scaledMass (N a) (β a) (r a))
    (hl : ∀ᶠ a in p, b.lostMass (β a) bad (f a) ≤ δ * b.fourMass (N a) (β a)) :
    ∃ i j, j ∉ bad i ∧ ∃ᶠ a in p, 2*(1-δ)*c / (2*(Fintype.card I:ℝ)^2) <
      b.cutPair f β r a i j :=
  outside_fixed_pair _ (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hd)) hc)
    (b.eventual_pair_lower hd ht hw hl)

theorem PairBoundary.limit_pair {u : I → I → ℝ} (hc : 0 < c) (hd : δ < 1)
    (ht : ∀ᶠ a in p, Even (N a) ∧ TestPartition (f a) ∧
      ∀ i j, j ∉ bad i → ∀ x, f a i x * f a j x = 0)
    (hw : ∀ᶠ a in p, c ≤ b.scaledMass (N a) (β a) (r a))
    (hl : ∀ᶠ a in p, b.lostMass (β a) bad (f a) ≤ δ * b.fourMass (N a) (β a))
    (hu : ∀ i j, j ∉ bad i → Tendsto (fun a => b.cutPair f β r a i j) p (𝓝 (u i j))) :
    ∃ i j, j ∉ bad i ∧ 0 < u i j := by
  have he := outside_lower_limit (b.eventual_pair_lower hd ht hw hl) hu
  by_contra! h
  have hz : outsidePairs bad u ≤ 0 :=
    sum_nonpos fun i _ => sum_nonpos fun j hj => h i j (mem_compl.mp hj)
  exact not_le.mpr (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hd)) hc) (he.trans hz)

end XuGap

#print axioms XuGap.PairBoundary.eventual_pair_lower
#print axioms XuGap.PairBoundary.frequent_pair
#print axioms XuGap.PairBoundary.limit_pair
