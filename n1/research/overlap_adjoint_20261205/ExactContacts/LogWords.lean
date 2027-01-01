import ExactContacts.LogOrders
import LinkVolume.WordTest

/-!
# An exact test on words of length times logarithmic side negligible per site
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Volume

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open SeaDisk BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeDag.BoundsSplit LatticeDag.Ordered LinkVolume
variable {tr : Trajectory} {i N j k m b : ℕ}

theorem words (tr : Trajectory) (i : ℕ) : AllAbsolute tr i ↔
    ∀ w : ∀ N, List (Slot (tr.size i N)),
      Vanishing tr i (fun N => middle tr i N * (w N).length) →
      ∃ b : ℕ, ∀ᶠ N in atTop,
        total (tr.β i N) (w N) / ‖denominatorA tr i N‖ ≤ (scale tr N^b)^(w N).length := by
  let X := fun N => List (Slot (tr.size i N))
  let Q := fun (N : ℕ) (w : X N) (b : ℕ) =>
    total (tr.β i N) w / ‖denominatorA tr i N‖ ≤ (scale tr N^b)^w.length
  let size := fun (N : ℕ) (w : X N) => middle tr i N * w.length
  let start : ∀ N, X N := fun _ => []
  have r : Thin (fun N => size N (start N)) (sites tr i) := by
    intro m
    exact Eventually.of_forall fun N => by simpa [start,size] using sites_pos tr i N
  have h : ∀ᶠ N in atTop, ∀ w, Monotone (Q N w) := by
    filter_upwards [scale_ge tr 1] with N a
    intro w b c le e
    exact e.trans (pow_le_pow_left₀ (pow_nonneg (scale_pos tr N).le _)
      (pow_le_pow_right₀ a le) _)
  obtain ⟨k,t⟩ := log_orders
  have g := path_test start r h (fun m => ⟨2*k*m,(t tr i m).mono (fun _ u => u.1)⟩)
  simp only [thin_iff] at g
  exact g

end ExactContacts.Volume
