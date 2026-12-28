import XuGap.BandBudget
import XuGap.BandIntegrals
import XuGap.OriginalPairFilter

/-!
# A single scalar band test for an actual pair at varying cutoff

The windows and reference bounds may vary with the cutoff. Only
the labels of the macroscopic profiles and excluded pairs stay fixed.
-/

noncomputable section
open Finset Filter Topology
namespace XuGap

variable {I : Type} [Fintype I] [DecidableEq I] {bad : I → Finset I} (b : PairBoundary)

def PairBoundary.bandRatio {n : ℕ} [NeZero n] (B : I → Finset (BoxSite n))
    (β r C κ p θ : ℝ) :=
  r^2 * (b.bandWeight β B C κ p θ * p) / b.partition n β

theorem PairBoundary.half_band_ratio {n : ℕ} [NeZero n] {C κ p θ : ℝ}
    {f : I → BoxSite n → ℝ} {B : I → Finset (BoxSite n)}
    (β r : ℝ) (hn : Even n) (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) (hb : CoversDiscarded bad B f)
    (ha : bandBudget n C κ p θ) :
    b.bandRatio B β r C κ p θ / 2 ≤
    outsidePairs bad (fun i j => b.pairMean β (r • f i) (r • f j)) := by
  apply le_trans _ (b.band_bound β hn hf hs hb ha.window ha.radius ha.regular
    (by linarith only [ha.loss]) r p)
  have he := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha.half
      (b.band_nonneg β B C κ p θ)) (sq_nonneg r)) (b.partition_pos hn β).le
  refine le_trans (le_of_eq ?_) he
  unfold bandRatio
  ring

variable {α : Type} {l : Filter α} {N : α → ℕ} [∀ a, NeZero (N a)]
    {β r C κ p θ : α → ℝ} {f : ∀ a, I → BoxSite (N a) → ℝ}
    {B : ∀ a, I → Finset (BoxSite (N a))} {c : ℝ}

theorem PairBoundary.band_eventual
    (ht : ∀ᶠ a in l, Even (N a) ∧ TestPartition (f a) ∧
      (∀ i j, j ∉ bad i → ∀ x, f a i x * f a j x = 0) ∧ CoversDiscarded bad (B a) (f a))
    (ha : ∀ᶠ a in l, bandBudget (N a) (C a) (κ a) (p a) (θ a))
    (hw : ∀ᶠ a in l, c ≤ b.bandRatio (B a) (β a) (r a) (C a) (κ a) (p a) (θ a)) :
    ∀ᶠ a in l, c/2 ≤ outsidePairs bad (b.cutPair f β r a) := by
  filter_upwards [ht,ha,hw] with a h d w
  exact (div_le_div_of_nonneg_right w (by norm_num : (0:ℝ) ≤ 2)).trans
    (b.half_band_ratio (β a) (r a) h.1 h.2.1 h.2.2.1 h.2.2.2 d)

theorem PairBoundary.band_limit [l.NeBot] {u : I → I → ℝ} (hc : 0 < c)
    (ht : ∀ᶠ a in l, Even (N a) ∧ TestPartition (f a) ∧
      (∀ i j, j ∉ bad i → ∀ x, f a i x * f a j x = 0) ∧ CoversDiscarded bad (B a) (f a))
    (ha : ∀ᶠ a in l, bandBudget (N a) (C a) (κ a) (p a) (θ a))
    (hw : ∀ᶠ a in l, c ≤ b.bandRatio (B a) (β a) (r a) (C a) (κ a) (p a) (θ a))
    (hu : ∀ i j, j ∉ bad i → Tendsto (fun a => b.cutPair f β r a i j) l (𝓝 (u i j))) :
    ∃ i j, j ∉ bad i ∧ 0 < u i j := by
  have he := outside_lower_limit (b.band_eventual ht ha hw) hu
  by_contra! h
  have hz : outsidePairs bad u ≤ 0 :=
    sum_nonpos fun i _ => sum_nonpos fun j hj => h i j (mem_compl.mp hj)
  exact not_le.mpr (half_pos hc) (he.trans hz)

end XuGap

#print axioms XuGap.PairBoundary.half_band_ratio
#print axioms XuGap.PairBoundary.band_eventual
#print axioms XuGap.PairBoundary.band_limit
