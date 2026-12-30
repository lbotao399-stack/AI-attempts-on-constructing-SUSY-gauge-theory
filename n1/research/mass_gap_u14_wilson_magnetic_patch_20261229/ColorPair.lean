import WilsonPatch.ColorUnit

/-!
# Cancellation of the two adjoint color matrices in a local mass insertion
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


def colorPair (g : Sites n) (i : RootColor n) : State n →ₗ[ℂ] State n :=
  (insertField (recolor g (fieldUnit i 0))).comp (insertField (recolor g (fieldUnit i 1)))

theorem color_expand (g : Sites n) (x : Site n) (d : Fin 3) (z : State n) :
    colorPair g (x,d) z = ∑ a : Fin 3, ∑ b : Fin 3,
      (adMatrix (g x) a d * adMatrix (g x) b d) •
       insertField (fieldUnit (x,a) 0) (insertField (fieldUnit (x,b) 1) z) := by
  rw [colorPair,LinearMap.comp_apply,color_unit,color_unit]
  simp only [sum_insertions,insert_scale,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mul_comm]

theorem color_mass (g : Sites n) (x : Site n) (z : State n) :
    ∑ d : Fin 3, colorPair g (x,d) z = ∑ d : Fin 3, plusPair (x,d) z := by
  simp_rw [color_expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp_rw [←Finset.sum_smul,color_orthogonal]
  simp [ite_smul,plusPair]

theorem two_colors (g : Sites n) (x y : Site n) (z : State n) :
    (∑ a : Fin 3, ∑ b : Fin 3, colorPair g (x,a) (colorPair g (y,b) z)) =
      ∑ a : Fin 3, ∑ b : Fin 3, singleMass (x,a) (singleMass (y,b) z) := by
  simp_rw [←map_sum,color_mass,double_mass]
  simp [plusPair,map_sum]

#print axioms XuGap.MagneticGrid.WilsonPatch.colorPair
#print axioms XuGap.MagneticGrid.WilsonPatch.color_expand
#print axioms XuGap.MagneticGrid.WilsonPatch.color_mass
#print axioms XuGap.MagneticGrid.WilsonPatch.two_colors

end XuGap.MagneticGrid.WilsonPatch
