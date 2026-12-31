import ChargeLimit.MixingGrowth
import ChargeLimit.MixingAlignment

/-! Conditional on the calibrated signed limit, relative two-point breaking on the fitted sequence recovers all separated orders. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}
variable {G : ℕ → Cube.Normalizer} {N : ℕ+} {Z : Cube.Normalizer}
variable {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
open Finite Contact

variable {a : Runs} {A : ℕ → Coefficients}

theorem restored_iff (hb : BoundedLimit L) (B : TestFamily)
    (hA : Approaches A (euclideanRows z y)) :
    Restored L hb.converges.cutoff A ↔ Quiet B L z y :=
  (recover B hb hA hA).symm.trans ((word_test B hb hA).trans (quiet_iff B hb z y).symm)

theorem orders (h : Cube.Calibration L G) (hb : BoundedLimit L) (ha : Valid a)
    (ht : Together (ratio G a) r) (hs : Active B L.table)
    (hA : Approaches A (euclideanRows 1 (Intrinsic.slope B L.table))) :
    RelativeSmall B L hb.converges.cutoff (ratio G a) (fitted L G a) ↔
      Tendsto r atTop (𝓝 (Intrinsic.slope B L.table)) ∧ Restored L hb.converges.cutoff A :=
  (fitted_iff h hb ha ht hs).trans (and_congr Iff.rfl (restored_iff hb B hA).symm)

theorem recover_pairs (h : Cube.Calibration L G) (hb : BoundedLimit L) (ha : Valid a)
    (ht : Together (ratio G a) r) (hs : Active B L.table)
    (he : RelativeSmall B L hb.converges.cutoff (ratio G a) (fitted L G a)) :
    ComparePairs L (fitted L G a) 1 (Intrinsic.slope B L.table) ∧
      AuxSmall B L hb.converges.cutoff (fitted L G a) 1 (Intrinsic.slope B L.table) := by
  obtain ⟨hr,hq⟩ := (fitted_iff h hb ha ht hs).mp he
  have hp := calibrated h hb.converges.scaling (at_order hb.converges 2) ha (ht.finite hr)
  have hc : Approaches (fun _ => euclideanRows 1 (Intrinsic.slope B L.table))
      (euclideanRows 1 (Intrinsic.slope B L.table)) := fun _ _ _ => tendsto_const_nhds
  exact ⟨hp,(hp.all_orders B hb (fitted_ok L G a) hc).mpr ((restored_iff hb B hc).mpr hq)⟩

theorem second_cost (h : Cube.Calibration L G) (hb : BoundedLimit L) (ha : Valid a)
    (ht : Together (ratio G a) r) (hs : Active B L.table)
    (he : RelativeSmall B L hb.converges.cutoff (ratio G a) (fitted L G a))
    (hy : Intrinsic.slope B L.table ≠ 0) (α : Component) :
    Tendsto (fun n => ‖Cube.colS G α.val n / Cube.colT G α.val n‖) atTop atTop :=
  required_growth h ha (ht.finite ((fitted_iff h hb ha ht hs).mp he).1 α) hy

end ChargeLimit.Mixing
