import ExactContacts.UniformExpense
import LinkVolume.Middle

/-!
# Controlling all orders above volume divided by logarithmic side
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Volume

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open SeaDisk BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeDag.BoundsSplit LatticeDag.Ordered LinkVolume
variable {tr : Trajectory} {i N j k m b : ℕ}

theorem log_scale (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, (2:ℝ)^middle tr i N ≤ scale tr N^2 := by
  filter_upwards [scale_ge tr (tr.side i)] with N h
  have a : (2:ℝ)^middle tr i N ≤ tr.size i N := by
    unfold LinkVolume.middle
    exact_mod_cast Nat.log2_self_le (NeZero.ne (tr.size i N))
  rw [size_factor] at a
  exact a.trans ((mul_le_mul_of_nonneg_right h (scale_pos tr N).le).trans_eq (sq _).symm)

theorem log_power {C : ℝ} (p : 1 ≤ C) (u : C ≤ 2^k)
    (h : (2:ℝ)^middle tr i N ≤ scale tr N^2)
    (a : sites tr i N ≤ m * (middle tr i N * j)) :
    C^sites tr i N ≤ (scale tr N^(2*k*m))^j := by
  apply (pow_le_pow_right₀ p a).trans
  apply (pow_le_pow_left₀ (zero_le_one.trans p) u _).trans
  rw [← pow_mul,show k*(m*(middle tr i N*j)) = middle tr i N*(k*m*j) by ring,
    pow_mul]
  apply (pow_le_pow_left₀ (by positivity) h _).trans_eq
  simp only [← pow_mul,mul_assoc]

theorem log_orders :
    ∃ k : ℕ, ∀ (tr : Trajectory) (i m : ℕ), ∀ᶠ N in atTop,
      (∀ w : List (Slot (tr.size i N)), sites tr i N ≤ m*(middle tr i N*w.length) →
        total (tr.β i N) w / ‖denominatorA tr i N‖ ≤ (scale tr N^(2*k*m))^w.length) ∧
      ∀ j ≤ pairCount (tr.size i N), sites tr i N ≤ m*(middle tr i N*j) →
        ‖amplitude (tr.size i N) (tr.β i N) j‖ ≤
          (j.factorial:ℝ) * (scale tr N^(2*k*m))^j := by
  obtain ⟨C,p,t⟩ := envelopes
  obtain ⟨k,u⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨k,fun tr i m => ?_⟩
  filter_upwards [t tr i,log_scale tr i] with N q h
  exact ⟨fun w e => (q.1 w).trans (log_power p u.le h e),fun j a e =>
    (q.2 j a).trans (mul_le_mul_of_nonneg_left (log_power p u.le h e) (Nat.cast_nonneg _))⟩

end ExactContacts.Volume
