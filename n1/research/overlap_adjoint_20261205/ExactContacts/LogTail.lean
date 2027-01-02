import ExactContacts.LogOrders
import LinkVolume.SparseTest

/-!
# Passing between capped and uncapped dyadic orders at logarithmic density
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Volume

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open SeaDisk BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeDag.BoundsSplit LatticeDag.Ordered LinkVolume
variable {tr : Trajectory} {i N j k m b : ℕ}
variable {f : ℕ → ℕ}

theorem forget_log {d : ℕ → ℕ}
    (p : Thin (fun N => middle tr i N * d N) (sites tr i)) :
    Thin d (sites tr i) := by
  intro m
  filter_upwards [p m,(middle_grows tr i).eventually (eventually_ge_atTop 1)] with N h u
  exact lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.le_mul_of_pos_left _ u)) h

theorem remove_cap
    (p : Thin (fun N => middle tr i N * testOrder (tr.size i N) (f N)) (sites tr i)) :
    Vanishing tr i (fun N => middle tr i N * 2^(f N+1)) := by
  apply thin_iff.mp
  intro m
  filter_upwards [p m,raw_index (drop_cap (forget_log p))] with N h u
  rwa [u.2] at h

theorem log_middle (tr : Trajectory) (i : ℕ) :
    Thin (fun N => middle tr i N * testOrder (tr.size i N) (middle tr i N)) (sites tr i) := by
  intro m
  filter_upwards [fine_size tr i (m*2)] with N h
  have w : 0 < tr.size i N := NeZero.pos _
  have t : testOrder (tr.size i N) (middle tr i N) ≤ 2 * tr.size i N := by
    apply (min_le_right _ _).trans
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le w.ne')
  apply lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.mul_le_mul (Nat.log2_le_self _) t))
  rw [show m*(tr.size i N*(2*tr.size i N)) = (m*2)*(tr.size i N)^2 by ring]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (pow_pos w 2))
  rw [← pow_succ']
  exact Nat.pow_le_pow_right w (by decide : 3 ≤ 4)

theorem log_large (tr : Trajectory) (i m : ℕ) :
    ∃ b, ∀ᶠ N in atTop, ∀ k, sites tr i N ≤ m*(middle tr i N*testOrder (tr.size i N) k) →
      capped tr i N k b := by
  obtain ⟨l,t⟩ := log_orders
  refine ⟨2*l*m,?_⟩
  filter_upwards [t tr i m] with N w
  exact fun k a _ => (Complex.re_le_norm _).trans (w.2 _ (min_le_left _ _) a)

end ExactContacts.Volume
