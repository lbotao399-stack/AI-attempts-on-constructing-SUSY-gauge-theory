import ExactContacts.GaugeCost
import LinkVolume.Envelopes

/-!
# Universal exponential bounds for the original antiperiodic moments
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Volume

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open SeaDisk BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeDag.BoundsSplit LatticeDag.Ordered LinkVolume
variable {tr : Trajectory} {i N j k m b : ℕ}

theorem uniform_expense :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (tr : Trajectory) (i : ℕ), ∀ᶠ N in atTop,
      (2:ℝ)^pairCount (tr.size i N) * expense tr i N ≤ C^sites tr i N := by
  obtain ⟨C,p,t⟩ := Radial.ap_uniform
  refine ⟨2^6*C,one_le_mul_of_one_le_of_one_le (by norm_num) p,fun tr i => ?_⟩
  filter_upwards [coupling_window tr i] with N q
  have w : expense tr i N ≤ C^sites tr i N :=
    (div_le_iff₀ (norm_pos_iff.mpr (denominatorA_nz tr i N))).mpr
      (t (tr.lattice i N) _ (tr.β_nonneg i N) q)
  apply (mul_le_mul_of_nonneg_left w (by positivity)).trans_eq
  rw [pair_sites,pow_mul,mul_pow]

theorem envelopes :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (tr : Trajectory) (i : ℕ), ∀ᶠ N in atTop,
      (∀ w : List (Slot (tr.size i N)),
        total (tr.β i N) w / ‖denominatorA tr i N‖ ≤ C^sites tr i N) ∧
      ∀ j ≤ pairCount (tr.size i N), ‖amplitude (tr.size i N) (tr.β i N) j‖ ≤
        (j.factorial:ℝ) * C^sites tr i N := by
  obtain ⟨C,p,t⟩ := uniform_expense
  refine ⟨C,p,fun tr i => ?_⟩
  filter_upwards [t tr i] with N q
  have h := (tr.lattice i N).even
  exact ⟨fun w => (div_le_div_of_nonneg_right (total_cap h _ w) (norm_nonneg _)).trans
    ((le_mul_of_one_le_left (expense_nn tr i N) (one_le_pow₀ (by norm_num))).trans q),
    fun j a => (moment_cap h _ a).trans (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _))⟩

end ExactContacts.Volume
