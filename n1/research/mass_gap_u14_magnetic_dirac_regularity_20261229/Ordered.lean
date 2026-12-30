import Regularity.Eliminate

/-!
# An exact two-source identity as a sum of diagonal readings
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open scoped ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {W : Submodule ℂ H} {F G : H →ₗ[ℂ] H} {J : H → H} {x y : H} {r t : ℝ}


def ordered (F G : H →ₗ[ℂ] H) (J : H → H) (x y : H) : ℂ :=
  ⟪x,F x⟫_ℂ * ⟪y,G y⟫_ℂ + ⟪x,G x⟫_ℂ * ⟪y,F y⟫_ℂ -
    ((-⟪x,F (J y)⟫_ℂ) * ⟪J x,G y⟫_ℂ + (-⟪x,G (J y)⟫_ℂ) * ⟪J x,F y⟫_ℂ) +
    (⟪x,F y⟫_ℂ * (-⟪J x,G (J y)⟫_ℂ) + ⟪x,G y⟫_ℂ * (-⟪J x,F (J y)⟫_ℂ))

def diagonal (F : H →ₗ[ℂ] H) (x : H) : ℝ := (⟪x,F x⟫_ℂ).re

def reduced (F : H →ₗ[ℂ] H) (J : H → H) (x y : H) : H :=
  direction x y J (diagonal F y) ⟪x,F y⟫_ℂ ⟪x,F (J y)⟫_ℂ

theorem sum_diagonals (p : RealForm J F) (q : RealForm J G) (a : Partner W J) (x y : H) :
    (diagonal F y:ℂ)^2 * ordered F G J x y =
      (diagonal F y:ℂ) * ⟪reduced F J x y,G (reduced F J x y)⟫_ℂ +
      (diagonal G y:ℂ) * ⟪reduced F J x y,F (reduced F J x y)⟫_ℂ := by
  unfold reduced diagonal ordered
  rw [p.twice a,q.twice a,p.flip a,q.flip a,p.evaluate a,q.evaluate a]
  unfold elimEntry
  rw [←p.real y,←p.real x,←q.real y,←q.real x]
  ring

theorem ordered_formula (p : RealForm J F) (q : RealForm J G) (a : Partner W J)
    (x y : H) (u : 0 < diagonal F y) :
    ordered F G J x y =
      (((diagonal F y * diagonal G (reduced F J x y) +
         diagonal G y * diagonal F (reduced F J x y)) / (diagonal F y)^2 : ℝ):ℂ) := by
  rw [Complex.ofReal_div,Complex.ofReal_pow,eq_div_iff (pow_ne_zero 2
    (Complex.ofReal_ne_zero.mpr u.ne')),mul_comm,sum_diagonals p q a,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_mul]
  simp only [diagonal,←p.real,←q.real]

#print axioms XuGap.MagneticGrid.Regularity.ordered
#print axioms XuGap.MagneticGrid.Regularity.diagonal
#print axioms XuGap.MagneticGrid.Regularity.reduced
#print axioms XuGap.MagneticGrid.Regularity.sum_diagonals
#print axioms XuGap.MagneticGrid.Regularity.ordered_formula

end XuGap.MagneticGrid.Regularity
