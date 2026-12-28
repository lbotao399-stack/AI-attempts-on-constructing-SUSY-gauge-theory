import XuGap.ChiralPartners
import XuGap.CrossedBracket
import XuGap.CoupledPairs
import XuGap.PairRotation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Exact rotation on the actual centered fields
-/

variable {n : ℕ}

def pairedWord (l : Line n) : OnTwins (Slot n) :=
  along l.sign (firstX charge l.row) (firstX charge (partner l.row))
    (secondX charge l.row) (secondX charge (partner l.row))

def splitWord (l : Line n) : OnTwins (Slot n) :=
  across (firstX charge l.row) (firstX charge (partner l.row))
    (secondX charge l.row) (secondX charge (partner l.row))

theorem rotates (l : Line n) : Rotating (generator n) (pairedWord l) (splitWord l) := by
  apply coupled l.square
  · rw [generator_first,l.chiral,map_smul]
  · rw [generator_second,l.chiral,map_smul]
  · rw [generator_first,l.mate,map_smul]
  · rw [generator_second,l.mate,map_smul]

variable [NeZero n] {U : Config n} {β : ℝ}

def moment (U : Config n) : OnTwins (Slot n) →ₗ[ℂ] ℂ where
  toFun T := read (T (double (original U)))
  map_add' A B := by rw [LinearMap.add_apply,map_add]
  map_smul' c A := by rw [LinearMap.smul_apply,map_smul,RingHom.id_apply]

theorem moment_zero (ha : gaugeDensity β U ≠ 0) (T : OnTwins (Slot n)) :
    moment U (bracket (generator n) T) = 0 := by
  change read ((generator n * T - T * generator n) (double (original U))) = 0
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    generator_right ha,map_zero,sub_zero,generator_left]

theorem actual_rotation (ha : gaugeDensity β U ≠ 0) (l : List (Line n)) :
    moment U (l.map pairedWord).prod =
      Complex.I ^ l.length * moment U (l.map splitWord).prod :=
  rotate_list (moment U) (generator n) pairedWord splitWord (moment_zero ha) rotates l

#print axioms XuGap.OriginalMeasure.Occupied.rotates
#print axioms XuGap.OriginalMeasure.Occupied.moment_zero
#print axioms XuGap.OriginalMeasure.Occupied.actual_rotation

end XuGap.OriginalMeasure.Occupied
