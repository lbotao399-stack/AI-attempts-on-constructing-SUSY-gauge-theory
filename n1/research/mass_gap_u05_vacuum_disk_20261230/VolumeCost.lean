import SeaDisk.WindowParity

/-! The first nontrivial even ordered moment imposes a minimum exponent on the contact bound. -/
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

theorem ordered_cost (tr : Trajectory) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ b : ℕ, b ≤ 2 →
      ((2:ℕ).factorial:ℝ) * (scale tr N ^ b)^2 <
        (globalMoment (tr.size i N) (tr.β i N) 2).re := by
  filter_upwards [tr.side_lim.eventually (eventually_ge_atTop 3)] with i r
  filter_upwards [boxes tr i,scale_ge tr 1] with N hn a
  intro b h
  refine lt_of_lt_of_le ?_ (second_floor hn _)
  have w := pow_le_pow_left₀ (show (0:ℝ) ≤ 3 by norm_num) r 4
  have e : (tr.size i N:ℝ) = tr.side i * scale tr N := by
    rw [scale,← tr.lattice_side i N,mul_assoc,mul_inv_cancel₀ (tr.a_pos N).ne',mul_one]
  rw [capacity,e,mul_pow]
  have v := pow_le_pow_left₀ (pow_nonneg (scale_pos tr N).le _) (pow_le_pow_right₀ a h) 2
  norm_num [Nat.factorial]
  have g := mul_le_mul_of_nonneg_right w (pow_nonneg (scale_pos tr N).le 4)
  linarith only [v,g,pow_pos (scale_pos tr N) 4]

#print axioms SeaDisk.ordered_cost

end SeaDisk
end
