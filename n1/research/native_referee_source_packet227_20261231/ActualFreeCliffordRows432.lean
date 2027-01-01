import ChargeCalibration.Clifford
import Mathlib.Tactic

/-! Exact local S divergence coefficient factorization in the
literal old Clifford frame. The input derivative array is indexed
by ordinary derivative and the six increasing curvature planes. -/
namespace ChargeCalibration
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

abbrev CurvDerivative := Fin 4 → Fin 6 → ℂ

def planeFirst : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def planeSecond : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

def maxwellRows (d : CurvDerivative) : Fin 4 → ℂ :=
  ![-d 1 0-d 2 1-d 3 2,
    d 0 0-d 2 3-d 3 4,
    d 0 1+d 1 3-d 3 5,
    d 0 2+d 1 4+d 2 5]

def bianchiRows (d : CurvDerivative) : Fin 4 → ℂ :=
  ![d 0 3-d 1 1+d 2 0,
    d 0 4-d 1 2+d 3 0,
    d 0 5-d 2 2+d 3 1,
    d 1 5-d 2 4+d 3 3]

def tripleFirst : Fin 4 → Fin 4 := ![0,0,0,1]
def tripleSecond : Fin 4 → Fin 4 := ![1,1,2,2]
def tripleThird : Fin 4 → Fin 4 := ![2,3,3,3]

def Sfirst (d : CurvDerivative) : Dirac :=
  ∑ μ : Fin 4, ∑ p : Fin 6, d μ p •
    (gammaSpin (planeFirst p) * gammaSpin (planeSecond p) * gammaSpin μ)

/-- Literal coefficient factorization through the four Maxwell and
four Bianchi equations; not a test at one direction or a rank guess. -/
theorem Sfirst_factor (d : CurvDerivative) :
    Sfirst d =
      -(∑ ν, maxwellRows d ν • gammaSpin ν) +
      ∑ t, bianchiRows d t •
        (gammaSpin (tripleFirst t) * gammaSpin (tripleSecond t) * gammaSpin (tripleThird t)) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Sfirst,maxwellRows,bianchiRows,planeFirst,planeSecond,
      tripleFirst,tripleSecond,tripleThird,gammaSpin,Fin.sum_univ_succ,
      Matrix.mul_apply,Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,
      Complex.I_sq] <;> ring

theorem Sfirst_zero (d : CurvDerivative)
    (hM : ∀ ν, maxwellRows d ν = 0)
    (hB : ∀ t, bianchiRows d t = 0) :
    Sfirst d = 0 := by
  rw [Sfirst_factor]
  simp [hM,hB]

/-- Gamma(F) times the Dirac equation is the second derivative term
of the literal conserved S. Here X may carry any remaining spectator
column; the matrix contraction is exactly the same. -/
def gammaF (F : Fin 6 → ℂ) : Dirac :=
  ∑ p : Fin 6, F p • (gammaSpin (planeFirst p) * gammaSpin (planeSecond p))

def Ssecond (F : Fin 6 → ℂ) (dX : Fin 4 → Dirac) : Dirac :=
  ∑ μ : Fin 4, gammaF F * gammaSpin μ * dX μ

theorem Ssecond_factor (F : Fin 6 → ℂ) (dX : Fin 4 → Dirac) :
    Ssecond F dX = gammaF F * (∑ μ, gammaSpin μ * dX μ) := by
  simp [Ssecond,Finset.mul_sum,mul_assoc]

theorem literal_S_divergence (d : CurvDerivative) (F : Fin 6 → ℂ) (X : Dirac)
    (dX : Fin 4 → Dirac)
    (hM : ∀ ν, maxwellRows d ν = 0)
    (hB : ∀ t, bianchiRows d t = 0)
    (hX : ∑ μ, gammaSpin μ * dX μ = 0) :
    Sfirst d * X + Ssecond F dX = 0 := by
  rw [Sfirst_zero d hM hB,Ssecond_factor,hX,zero_mul,mul_zero,add_zero]

end
end ChargeCalibration

#print axioms ChargeCalibration.Sfirst_factor
#print axioms ChargeCalibration.literal_S_divergence
