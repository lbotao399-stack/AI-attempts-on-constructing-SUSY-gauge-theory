import ChargeLimit.MixingRelativeTest

/-! An exact criterion on the regulated signed correlations for the existence of a nontrivial coefficient direction. -/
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

def Checks (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c)
    (G : ℕ → Cube.Normalizer) :=
  Minors (column B L hc G 1 0) (column B L hc G 0 1)

theorem criterion (h : Cube.Calibration L G) (hb : BoundedLimit L) :
    Checks B L hb.converges.cutoff G ↔
      ∃ z y : ℂ, (z ≠ 0 ∨ y ≠ 0) ∧ Quiet B L z y :=
  (measured_columns B h hb.converges.scaling (at_order hb.converges 2)).exists hb

theorem selection (h : Cube.Calibration L G) (hb : BoundedLimit L) :
    Checks B L hb.converges.cutoff G ↔
      ∃ r : ℕ → ℂ, RelativeSmall B L hb.converges.cutoff (fun _ => r)
        (family L G 1 (fun _ => r)) := by
  have ht := at_order hb.converges 2
  refine (measured_columns B h hb.converges.scaling ht).projective.trans ?_
  exact exists_congr fun r => (relative_iff h hb.converges.scaling ht (together_const r)).symm

variable {R : Factors}

theorem responsive (h : Cube.Calibration L G) (hb : BoundedLimit L)
    (ha : Active B L.table) (hc : Together R r) :
    RelativeSmall B L hb.converges.cutoff R (family L G 1 R) ↔
      Tendsto r atTop (𝓝 (Intrinsic.slope B L.table)) ∧
        Quiet B L 1 (Intrinsic.slope B L.table) := by
  have ht := at_order hb.converges 2
  exact (relative_iff h hb.converges.scaling ht hc).trans
    (((measured_columns _ h hb.converges.scaling ht).active ha).trans
      (and_congr Iff.rfl (Intrinsic.bounded_iff hb B _ _)))

end ChargeLimit.Mixing
