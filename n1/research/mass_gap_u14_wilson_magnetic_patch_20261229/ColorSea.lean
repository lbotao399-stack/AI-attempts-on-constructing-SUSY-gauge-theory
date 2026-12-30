import WilsonPatch.ColorAlgebra

/-!
# Covariance of the complete occupied matrix across all magnetic seams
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


variable [NeZero n]

theorem kernel_frame (g : Sites n) (A : Config n) (w : Site n → Fin 4 → ℝ) :
    conjugateColor g (fineKernel A w) = fineKernel (changeFrame 1 g A) w := by
  have e (μ : Fin 4) : conjugateColor g (fineShift A w μ) =
      fineShift (changeFrame 1 g A) w μ := (shift_color A w μ g).symm
  simp only [fineKernel,chir,map_mul,conjugate_spin,map_add,map_neg,conjugate_one,map_sum,
    map_sub,map_smul,conjugate_star,e]

theorem occupied_frame (g : Sites n) (A : Config n) (w : Site n → Fin 4 → ℝ) :
    fineOccupied (seam (changeFrame (transitions n) g A)) w =
      conjugateColor g (fineOccupied (seam A) w) := by
  rw [seam_change,fineOccupied,fineOccupied,map_smul,map_add,conjugate_one,
    conjugate_polarity,kernel_frame]

#print axioms XuGap.MagneticGrid.WilsonPatch.kernel_frame
#print axioms XuGap.MagneticGrid.WilsonPatch.occupied_frame

end XuGap.MagneticGrid.WilsonPatch
