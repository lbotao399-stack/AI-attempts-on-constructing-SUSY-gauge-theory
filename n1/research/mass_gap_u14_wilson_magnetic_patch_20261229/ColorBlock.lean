import WilsonPatch.SeamFrame
import BareReadings

/-!
# Site gauge action on spin and on the original sparse Wilson shifts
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


def colorBlock (g : Sites n) : Op n :=
  blockShift (Equiv.refl (Site n)) (fun x => fiberColor (adMatrix (g x)))

theorem color_left (g : Sites n) : star (colorBlock g) * colorBlock g = 1 := by
  apply blockShift_unitaryL
  intro x
  rw [fiberColor_star,fiberColor_mul,adjoint_unitaryL,fiberColor_one]

theorem color_right (g : Sites n) : colorBlock g * star (colorBlock g) = 1 := by
  apply blockShift_unitaryR
  intro x
  rw [fiberColor_star,fiberColor_mul,adjoint_unitaryR,fiberColor_one]

theorem color_spin (g : Sites n) (T : SpinM) :
    colorBlock g * liftSpin T = liftSpin T * colorBlock g := by
  rw [colorBlock,liftSpin_block,blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_apply,fiber_spin_color_commute]

variable [NeZero n]

theorem all_shift (A : Config n) (w : Site n → Fin 4 → ℝ) (μ : Fin 4) :
    fineShift A w μ = blockShift (advancePerm μ)
      (fun x => (w x μ:ℂ) • fiberColor (adMatrix (A (x,μ)))) := by
  ext i j
  by_cases h : j.1 = advance i.1 μ <;> by_cases p : i.2.1 = j.2.1 <;>
    simp [blockShift,fineShift,advancePerm,fiberColor,adMatrix,
      Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,h,p]

theorem shift_color (A : Config n) (w : Site n → Fin 4 → ℝ) (μ : Fin 4) (g : Sites n) :
    fineShift (changeFrame 1 g A) w μ =
      colorBlock g * fineShift A w μ * star (colorBlock g) := by
  rw [all_shift,all_shift,colorBlock,blockShift_star,blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_trans,Equiv.trans_refl,Equiv.refl_symm]
  simp only [changeFrame,Pi.one_apply,mul_one,inv_one,endpoint,
    Equiv.trans_apply,Equiv.refl_apply,Equiv.refl_symm,advancePerm,
    Equiv.coe_fn_mk,adjoint_mul,adjoint_inverse,fiberColor_star,Matrix.mul_smul,
    Matrix.smul_mul,fiberColor_mul]

#print axioms XuGap.MagneticGrid.WilsonPatch.colorBlock
#print axioms XuGap.MagneticGrid.WilsonPatch.color_left
#print axioms XuGap.MagneticGrid.WilsonPatch.color_right
#print axioms XuGap.MagneticGrid.WilsonPatch.color_spin
#print axioms XuGap.MagneticGrid.WilsonPatch.all_shift
#print axioms XuGap.MagneticGrid.WilsonPatch.shift_color

end XuGap.MagneticGrid.WilsonPatch
