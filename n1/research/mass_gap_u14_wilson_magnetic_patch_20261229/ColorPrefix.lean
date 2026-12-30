import WilsonPatch.ColorSpace
import WilsonPatch.ColorPair

/-!
# Transport of two creators on a Slater list, with the plus bra fixed
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module Matrix
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config SU2 adjColor liftSpin
  chir polarity signCoeff slack advance spinJ gammaSpin)
open XuGap.ActualU1BlockShiftU01 (blockShift blockShift_mul blockShift_star
  blockShift_unitaryL blockShift_unitaryR)
open XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n m k : ℕ} {P Q : Submodule ℂ (Fields n)}


def prependPair (i : RootColor n) (w : List (Fields n)) :=
  fieldUnit i 0 :: fieldUnit i 1 :: w

theorem plus_load (i : RootColor n) (w : List (Fields n)) :
    filled (prependPair i w) = plusPair i (filled w) := by
  rw [prependPair,filled,filled,plusPair]

theorem color_load (g : Sites n) (i : RootColor n) (w : List (Fields n)) :
    filled ((prependPair i w).map (recolor g)) =
      colorPair g i (filled (w.map (recolor g))) := by
  rw [prependPair,List.map_cons,List.map_cons,filled,filled,colorPair,LinearMap.comp_apply]

theorem fixed_bra (g : Sites n) (a : Roster (physicalPlus n) m) (w : List (Fields n)) :
    ⟪a.ket,filled w⟫_ℂ = ⟪a.ket,filled (w.map (recolor g))⟫_ℂ := by
  have e := color_wedge g a (color_plus g) w
  rw [roster_unique a (rotated g (color_plus g) a)] at e
  exact e.symm

#print axioms XuGap.MagneticGrid.WilsonPatch.prependPair
#print axioms XuGap.MagneticGrid.WilsonPatch.plus_load
#print axioms XuGap.MagneticGrid.WilsonPatch.color_load
#print axioms XuGap.MagneticGrid.WilsonPatch.fixed_bra

end XuGap.MagneticGrid.WilsonPatch
