import AxialCopies.Parents
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The same smooth nonincreasing profile is used on the squared radial variable in (10.10) and (10.16). Its values at both endpoints are fixed. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b : Fin 3 → ℝ} {c t : ℝ}

structure Profile where
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  nonneg : ∀ x, 0 ≤ χ x
  one : ∀ x, χ x ≤ 1
  active : ∀ x, 0 ≤ x → x ≤ 1 → χ x = 1
  zero : ∀ x, 4 ≤ x → χ x = 0
  order : AntitoneOn χ (Set.Ici 0)

def profile : Profile where
  χ x := Real.smoothTransition ((4-x)/3)
  smooth := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  nonneg _ := Real.smoothTransition.nonneg _
  one _ := Real.smoothTransition.le_one _
  active _ _ h := Real.smoothTransition.one_of_one_le (by linarith)
  zero _ h := Real.smoothTransition.zero_of_nonpos (by linarith)
  order := by
    intro x _ y _ h
    exact Real.smoothTransition.monotone (by linarith)

def square (a : Fin 3 → ℝ) := ∑ i, (a i)^2

theorem smooth_square : ContDiff ℝ ∞ square :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

theorem square_nn (a : Fin 3 → ℝ) : 0 ≤ square a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem square_zero : square 0 = 0 := by simp [square]

theorem square_scale (s : ℝ) (a : Fin 3 → ℝ) : square (s • a) = s^2*square a := by
  simp [square,mul_pow,Finset.mul_sum]

theorem square_neg (a : Fin 3 → ℝ) : square (-a) = square a := by simp [square]

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.Profile
#print axioms XuGap.FrozenLog.profile
#print axioms XuGap.FrozenLog.square
#print axioms XuGap.FrozenLog.smooth_square
#print axioms XuGap.FrozenLog.square_nn
#print axioms XuGap.FrozenLog.square_zero
#print axioms XuGap.FrozenLog.square_scale
#print axioms XuGap.FrozenLog.square_neg
