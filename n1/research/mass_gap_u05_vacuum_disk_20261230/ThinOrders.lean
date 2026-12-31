import SeaDisk.SmallOrders
import SeaDisk.RateBarrier

/-! At bare mass aρ with ρ² ≥ a, even a growing initial Taylor window has negligible share. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

theorem window_size (tr : Trajectory) (i N : ℕ) (ρ : ℝ) (q : tr.a N ≤ ρ^2) :
    tr.side i^4 / 100 ≤ tr.a N * width (tr.size i N) (tr.a N * ρ) := by
  rw [width,← tr.lattice_side i N]
  have z := tr.a_pos N
  linarith only [mul_le_mul_of_nonneg_left q
    (show 0 ≤ (tr.size i N:ℝ)^4 * tr.a N^3 by positivity)]

theorem low_decay (tr : Trajectory) (i l : ℕ) :
    ∀ᶠ N in atTop, ∀ ρ : ℝ, 0 ≤ ρ → tr.a N*ρ ≤ 1 → tr.a N ≤ ρ^2 →
      ∀ d : ℕ, (d:ℝ) ≤ width (tr.size i N) (tr.a N*ρ) →
        lowOrders (tr.size i N) (tr.β i N) (tr.a N*ρ) d ≤ tr.a N^l := by
  have g : 0 < tr.side i^4/100 := by have := side_strict tr i; positivity
  filter_upwards [boxes tr i,(time_small tr l).eventually (gt_mem_nhds g)] with N hn t
  intro ρ p b q d h
  have a := tr.a_pos N
  have w := le_of_mul_le_mul_left (t.le.trans (window_size tr i N ρ q)) a
  apply le_trans (low_small hn _ (mul_nonneg a.le p) b h)
  apply le_trans (Real.exp_le_exp.mpr (neg_le_neg w))
  rw [Real.exp_neg,heat_exp,scale,inv_pow,inv_inv]

#print axioms SeaDisk.window_size
#print axioms SeaDisk.low_decay

end SeaDisk
end
