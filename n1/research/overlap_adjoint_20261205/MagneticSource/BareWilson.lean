import BareSpin

/-!
# Wilson shifts on both spin prescriptions, with the magnetic seam on P
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
variable [NeZero n]

def fineShift (U : Config n) (w : Site n → Fin 4 → ℝ) (μ : Fin 4) : Op n :=
  fun i j => if j.1 = advance i.1 μ ∧ i.2.1=j.2.1 then
    (w i.1 μ:ℂ) * (adjColor (U (i.1,μ)) i.2.2 j.2.2 : ℂ) else 0

theorem fine_real (U : Config n) (w : Site n → Fin 4 → ℝ) (μ : Fin 4) :
    jReal (spinAct n) (fineShift U w μ) := by
  unfold jReal spinAct
  ext i j
  rw [right_spin,left_spin]
  by_cases e : j.1 = advance i.1 μ
  · simp [fineShift,e,ite_mul,mul_ite,Complex.star_def,apply_ite (starRingEnd ℂ)]
    ring
  simp [fineShift,e]

def fineKernel (U : Config n) (w : Site n → Fin 4 → ℝ) : Op n :=
  chir * (-1 + ∑ μ, (1 - (1/2:ℂ) • (fineShift U w μ + star (fineShift U w μ)) +
    liftSpin (gammaSpin μ) * ((1/2:ℂ) • (fineShift U w μ - star (fineShift U w μ)))))

theorem kernel_real (U : Config n) (w : Site n → Fin 4 → ℝ) :
    jReal (spinAct n) (fineKernel U w) := by
  refine jReal_mul _ _ _ (real_lift _ _ real_grading)
    (jReal_add _ _ _ (by simpa using jReal_sub (spinAct n) _ _ (real_zero _) (jReal_one _)) ?_)
  refine real_sum _ _ fun μ => ?_
  have a := fine_real U w μ
  have b := jReal_adjoint _ _ (spin_transpose _) a
  exact jReal_add _ _ _ (jReal_sub _ _ _ (jReal_one _)
    (real_scaled (jReal_add _ _ _ a b) _ (by norm_num)))
    (jReal_mul _ _ _ (real_lift _ _ (real_clifford μ))
    (real_scaled (jReal_sub _ _ _ a b) _ (by norm_num)))

def antiphase (x : Site n) (μ : Fin 4) : ℝ := (spinSeam x μ).re

theorem antishift (U : Config n) (μ : Fin 4) : fineShift U antiphase μ = shift U μ := by
  ext i j
  unfold fineShift shift antiphase spinSeam
  split_ifs <;> simp

theorem anti_kernel (U : Config n) : fineKernel U antiphase = wilsonH U := by
  simp only [fineKernel,wilsonH,wilsonX,wilsonLap,wilsonDiff,antishift]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.fine_real
#print axioms XuGap.MagneticGrid.kernel_real
#print axioms XuGap.MagneticGrid.antishift
#print axioms XuGap.MagneticGrid.anti_kernel
