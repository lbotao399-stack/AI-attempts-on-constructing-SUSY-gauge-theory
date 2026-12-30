import YM.CF.Hive.Lino
import YM.CF.Urn.Still

/-! # The activities of the block expansion are invariant under fourth roots of unity -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace YM.CF.Hive
open Finset Fock Lattice Rush SU Drapes Fir Peaks Dial Paige Brace Vault Tulip Tenant Phase Broc Scroll Thera Branch Laic Cube
open Urn Hake Levier Spire Scree Stilo Acorn Nacre Skye
open scoped Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra
variable {B m L : Side} {k j : ℕ} {a b c e H : ℝ} {o : Odd L.val} {Y : Pricing j L o (Thread j)}
  {P : Grasp Y B e} {I : Aim (CSide m B)} {M : Male}

theorem still_hula {V : ∀ S : Seal (Skye.Seat (CSide m B)), Lend m B e S} (h : Vista P M I V k H b c a)
    {S : Seal (Skye.Seat (CSide m B))} (g : Grove (terr _) S) (x : Castle m B e S) (U : Ids (CSide m B))
    (X : Finset (Seal (Skye.Seat (CSide m B)))) : Still (hula V S x U X) := by
  classical
  unfold hula; dsimp only
  rw [map_sum]
  refine Still.sum (ι:=(V (actS (chip S U) S)).slots) univ fun i _ => ?_
  split
  · have l := ((h.carry _ (grove_t _ _ g)).1 i).2
    have v (z) : Still (vowC ((V (actS (chip S U) S)).crew i) z) := (still_word l).smul _
    exact Still.lot (Still.lot (v _) _ _ _) _ _ _
  · rw [map_zero]; exact Still.zero
end YM.CF.Hive
end
