import GoT.Defs

/-! Exact spin matrices (`gammaSpin`, `gradingSpin`, `spinJ`, `chargeSpin`) from
`XuGap.ActualFiniteSU2OverlapU01`, the three spin-matrix identities from U01/U02,
and the raw polynomial/profile definitions (`Letter`, `Factor`, `Raw`, `word`,
`R4`, `profile`) from `LatticeGap.Fields` / `LatticeGap.Limit`. -/

noncomputable section

open scoped BigOperators ContDiff SchwartzMap Matrix
open Complex Matrix GoT

namespace XuGap.ActualFiniteSU2OverlapU01

def gammaSpin : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0,0,0,-I;0,0,-I,0;0,I,0,0;I,0,0,0],
    !![0,0,0,-1;0,0,1,0;0,1,0,0;-1,0,0,0],
    !![0,0,-I,0;0,0,0,I;I,0,0,0;0,-I,0,0],
    !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0]]

def gradingSpin : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,0,0,0;0,1,0,0;0,0,-1,0;0,0,0,-1]

def spinJ : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,1,0,0;-1,0,0,0;0,0,0,1;0,0,-1,0]

def chargeSpin : Matrix (Fin 4) (Fin 4) ℂ := -spinJ * gradingSpin

end XuGap.ActualFiniteSU2OverlapU01

namespace XuGap.ActualU2ChargeOrientation
open XuGap.ActualFiniteSU2OverlapU01

theorem chargeSpin_literal : chargeSpin = !![(0:ℂ),-1,0,0;1,0,0,0;0,0,0,1;0,0,-1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chargeSpin, spinJ, gradingSpin, Matrix.mul_apply, Fin.sum_univ_succ]

end XuGap.ActualU2ChargeOrientation

namespace XuGap.ActualU1WilsonFrameU01
open XuGap.ActualFiniteSU2OverlapU01

theorem grading_gamma (i : Fin 4) : gradingSpin * gammaSpin i = -(gammaSpin i * gradingSpin) := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [gradingSpin, gammaSpin, Matrix.mul_apply, Fin.sum_univ_succ]

theorem gamma_sq (i : Fin 4) : gammaSpin i * gammaSpin i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [gammaSpin, Matrix.mul_apply, Fin.sum_univ_four, Complex.I_mul_I]

private theorem gamma_cliff_lt (i j : Fin 4) (h : i < j) :
    gammaSpin i * gammaSpin j = -(gammaSpin j * gammaSpin i) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | (
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [gammaSpin, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_four, Complex.I_mul_I])

theorem gamma_cliff (i j : Fin 4) (h : i ≠ j) :
    gammaSpin i * gammaSpin j = -(gammaSpin j * gammaSpin i) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact gamma_cliff_lt i j hlt
  · have h2 := gamma_cliff_lt j i hgt
    rw [h2, neg_neg]

end XuGap.ActualU1WilsonFrameU01

namespace XuGap.ActualU2SpinReality
open XuGap.ActualFiniteSU2OverlapU01

theorem gamma_transpose_spinJ (μ : Fin 4) : (gammaSpin μ)ᵀ * spinJ = spinJ * gammaSpin μ := by
  ext a b
  fin_cases μ <;> fin_cases a <;> fin_cases b <;>
    norm_num [gammaSpin, spinJ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]

end XuGap.ActualU2SpinReality

namespace LatticeGap

inductive Letter
  | curv (ds : List (Fin 4)) (ρ σ : Fin 4)
  | gluino (ds : List (Fin 4)) (α : Fin 4)
  deriving DecidableEq

abbrev Factor := Letter × Fin 3

abbrev Raw := FreeAlgebra ℂ Factor

def word (l : List Factor) : Raw := (l.map (FreeAlgebra.ι ℂ)).prod

abbrev R4 := Fin 4 → ℝ

def profile (γ : List (Fin 4)) (f : Test) : Test :=
  γ.foldr (fun μ h => LineDeriv.lineDerivOpCLM ℂ Test (EuclideanSpace.single (μ + 1) (1 : ℝ)) h) f

end LatticeGap
