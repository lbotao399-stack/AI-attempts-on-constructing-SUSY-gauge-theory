import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
namespace XuGap.NativeSchwartz
open Matrix
noncomputable section
def originalU11SpatialPauli851 (x y z:ℝ):Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z:ℂ),(x:ℂ)-Complex.I*(y:ℂ);(x:ℂ)+Complex.I*(y:ℂ),-(z:ℂ)]

theorem originalU11SpatialPauliSquare851 (x y z:ℝ):
    originalU11SpatialPauli851 x y z * originalU11SpatialPauli851 x y z =
      (((x:ℂ)^2+(y:ℂ)^2+(z:ℂ)^2) • (1:Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [originalU11SpatialPauli851,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

def originalU11BoostSpin851 (E x y z m:ℝ):Matrix (Fin 2) (Fin 2) ℂ :=
  (m:ℂ)⁻¹ • ((E:ℂ) • 1 + originalU11SpatialPauli851 x y z)

theorem originalU11BoostSpinTrace851 (E x y z m:ℝ):
    Matrix.trace (originalU11BoostSpin851 E x y z m) = (2:ℂ)*(E:ℂ)/(m:ℂ):=by
  simp [originalU11BoostSpin851,originalU11SpatialPauli851,Matrix.trace,Fin.sum_univ_two]
  ring

theorem originalU11RestCurrentTrace851 (E x y z m s s' a b c:ℝ):
    Matrix.trace
      ((((s:ℂ)*(2/3)+(s':ℂ)*(1/3))*((a:ℂ)^2+(b:ℂ)^2+(c:ℂ)^2)) •
          originalU11BoostSpin851 E x y z m) =
      (((4:ℂ)*(s:ℂ)+(2:ℂ)*(s':ℂ))/3) * ((E:ℂ)/(m:ℂ)) *
        ((a:ℂ)^2+(b:ℂ)^2+(c:ℂ)^2) := by
  simp [originalU11BoostSpinTrace851]
  ring

#print axioms originalU11SpatialPauliSquare851
#print axioms originalU11BoostSpinTrace851
#print axioms originalU11RestCurrentTrace851
end
end XuGap.NativeSchwartz
