import ExactContacts.WindowWords
import ExactContacts.LinearTest

/-!
# The remaining sparse word bound only needs the retained configurations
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

def retained (tr : Trajectory) (i : ℕ)
    (S : ∀ N, List (Slot (tr.size i N)) → Set (Config (tr.size i N))) :=
  ∀ w : ∀ N, List (Slot (tr.size i N)),
    Vanishing tr i (fun N => middle tr i N * (w N).length) →
    ∃ b : ℕ, ∀ᶠ N in atTop,
      kept (tr.β i N) (S N (w N)) (w N) / ‖denominatorA tr i N‖ ≤
        (scale tr N^b)^(w N).length

theorem trimmed_disk (tr : Trajectory) (i : ℕ)
    (S : ∀ N, List (Slot (tr.size i N)) → Set (Config (tr.size i N)))
    (a : ∀ᶠ N in atTop, ∀ w, MeasurableSet (S N w) ∧
      (∫ U in S N w, insertion (tr.β i N) w U ∂linkMeasure (tr.size i N)) ≤ ‖denominatorA tr i N‖) :
    Exclusion tr i ↔ retained tr i S := by
  obtain ⟨g,_,h,_⟩ := SeaDisk.equivalence tr i
  rw [←g,h,Volume.words]
  constructor
  · intro b w u
    obtain ⟨k,t⟩ := b w u
    exact ⟨k,t.mono fun N v => (div_le_div_of_nonneg_right
      (kept_le (tr.β i N) (S N (w N)) _) (norm_nonneg _)).trans v⟩
  intro b w u
  obtain ⟨k,t⟩ := b w u
  refine ⟨k+1,?_⟩
  filter_upwards [a,scale_ge tr 2,t] with N j l e
  exact kept_back (tr.lattice i N) (tr.β_nonneg i N) _ _ (j _).1 (j _).2 l k e

end ExactContacts.Fluctuation
