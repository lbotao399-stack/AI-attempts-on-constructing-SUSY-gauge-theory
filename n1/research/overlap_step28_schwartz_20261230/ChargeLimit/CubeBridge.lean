import ChargeLimit.CubeAligned

/-! The calibrated 24-component clover may be used for the actual
one-sided breaking test in the construction. The variation is kept
fixed. The coefficients z,y are independent of the test and component. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}
open Ordered Filter
open scoped Topology SchwartzMap
variable {N : ℕ+} {L : Regulators} {Z : Normalizer} {z y : ℂ}
open GNS Heat Physical Reconstruction Coordinates
variable {G : ℕ → Normalizer} {w : ℂ}
variable {D : Type} [AddCommGroup D] [Module ℂ D] {E : Entries D}
variable {F : ℝ → Three → D → D} {J : Carrier E} {U : Evolution J F}
variable {V : UnitEnd U.flow} {B : TestFamily}

theorem Calibration.first_iff (h : Calibration L G) {A : Heat.Rows U.flow}
    (ha : Reflected A) (hm : LatticeWard.Match L A V) :
    Bridge.First A V B z y w ↔ w ≠ 0 ∧
      LatticeWard.AuxSmall B L hm.bounded.converges.cutoff (family L G z y) z y ∧
      LatticeWard.BilinearTest A V B z y w := by
  rw [h.quiet B hm.bounded,LatticeWard.first_iff ha hm]

theorem Calibration.all_orders (h : Calibration L G) (B : TestFamily) (hb : BoundedLimit L)
    {A : ℕ → LatticeWard.Coefficients} (ha : LatticeWard.Approaches A
      (LatticeWard.euclideanRows z y)) :
    LatticeWard.AuxSmall B L hb.converges.cutoff (family L G z y) z y ↔
      LatticeWard.Restored L hb.converges.cutoff A := by
  have ht := h.both hb.converges.scaling (LatticeWard.at_order hb.converges 2) z y
  exact ht.all_orders B hb (fun n => (h.equivariant n).admissible _ _ _) ha

end ChargeLimit.Cube
