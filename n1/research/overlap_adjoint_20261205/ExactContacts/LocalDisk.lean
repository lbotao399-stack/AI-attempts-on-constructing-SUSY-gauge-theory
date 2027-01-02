import ExactContacts.ReducedDisk

/-!
# Original mass disk after a word-dependent local-product exclusion
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open PairedWords BoundaryWords SeaDisk LinkVolume

theorem local_disk (d m : ℕ) {L : ℝ} (a : vacuum_product d m (1/2) 2 L)
    (tr : Trajectory) (i : ℕ) (r : ∀ N, List (Slot (tr.size i N)) → ℝ)
    (F : ∀ N, List (Slot (tr.size i N)) → Site (tr.size i N) → Config (tr.size i N) → ℂ)
    (h : ∀ᶠ N in atTop, ∀ w, 0 < r N w ∧
      ∃ x, localFamily d m (tr.β i N) (r N w) x (F N w)) :
    Exclusion tr i ↔ retained tr i (fun N w => thin false (F N w) (r N w) L) := by
  obtain ⟨M,p⟩ := a
  apply trimmed_disk
  filter_upwards [h,trajectory_size tr i M,(Curvature.running tr i).eventually_ge_atTop 1,
    coupling_window tr i] with N g j s t
  intro w
  obtain ⟨y,x,f⟩ := g w
  have u := p (tr.lattice i N) j _ s t false
  exact ⟨thin_meas false (fun i => (f i).1) _ _,
    (words_rejected (tr.lattice i N).even u y f w).trans
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))⟩

theorem simultaneous (d m : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ vacuum_product d m (1/2) 2 L ∧ pair_product d m (1/2) 2 L :=
  common_product d m (by norm_num) (by norm_num)

end ExactContacts.Fluctuation
