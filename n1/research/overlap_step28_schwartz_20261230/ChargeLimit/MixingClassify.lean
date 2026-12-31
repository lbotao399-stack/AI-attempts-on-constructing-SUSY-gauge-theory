import ChargeLimit.MixingTransfer

/-! Classification of fitted sequences using the measured relative breaking. No hypothesis of convergence or boundedness of the physical mixing ratios. -/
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

variable {a : Runs}

theorem dichotomy (h : Cube.Calibration L G) (hb : BoundedLimit L) (ha : Valid a)
    (ht : Together (ratio G a) r)
    (he : RelativeSmall B L hb.converges.cutoff (ratio G a) (fitted L G a)) :
    (Active B L.table ∧
      (∀ α : Component, Tendsto (ratio G a α.val) atTop (𝓝 (Intrinsic.slope B L.table))) ∧
      Quiet B L 1 (Intrinsic.slope B L.table)) ∨
    (Quiet B L 0 1 ∧ (Quiet B L 1 0 ∨ Tendsto (fun n => size (r n)) atTop atTop)) := by
  have hc := measured_columns B h hb.converges.scaling (at_order hb.converges 2)
  have hh := hc.quiet hb ((transfer h hb ha ht).mp he)
  exact hh.imp_left fun h₀ => ⟨h₀.1,ht.finite h₀.2.1,h₀.2.2⟩

theorem fitted_iff (h : Cube.Calibration L G) (hb : BoundedLimit L) (ha : Valid a)
    (ht : Together (ratio G a) r) (hs : Active B L.table) :
    RelativeSmall B L hb.converges.cutoff (ratio G a) (fitted L G a) ↔
      Tendsto r atTop (𝓝 (Intrinsic.slope B L.table)) ∧
        Quiet B L 1 (Intrinsic.slope B L.table) :=
  (replace (ha.eventual h)).trans (responsive h hb hs ht)

theorem fitted_minors (h : Cube.Calibration L G) (hb : BoundedLimit L) (ha : Valid a)
    (ht : Together (ratio G a) r)
    (he : RelativeSmall B L hb.converges.cutoff (ratio G a) (fitted L G a)) :
    Checks B L hb.converges.cutoff G := by
  have hc := measured_columns B h hb.converges.scaling (at_order hb.converges 2)
  exact hc.projective.mpr ⟨r,(transfer h hb ha ht).mp he⟩

end ChargeLimit.Mixing
