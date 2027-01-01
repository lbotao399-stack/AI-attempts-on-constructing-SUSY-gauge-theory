import ChargeCalibration.Clifford
import Mathlib.Tactic

/-! Exact local S divergence coefficient factorization in the
literal old Clifford frame. The input derivative array is indexed
by ordinary derivative and the six increasing curvature planes. -/
namespace ChargeCalibration
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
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

private theorem gamma_triple_reduce_left (a b : Fin 4) (hab : a ≠ b) :
    gammaSpin a * gammaSpin b * gammaSpin a = -gammaSpin b := by
  rw [mul_assoc, gamma_cliff b a hab.symm, mul_neg, ← mul_assoc, gamma_sq, one_mul]

private theorem gamma_triple_reduce_right (a b : Fin 4) :
    gammaSpin a * gammaSpin b * gammaSpin b = gammaSpin a := by
  rw [mul_assoc, gamma_sq, mul_one]

private theorem gamma_triple_swap23 (a b c : Fin 4) (hbc : b ≠ c) :
    gammaSpin a * gammaSpin b * gammaSpin c = -(gammaSpin a * gammaSpin c * gammaSpin b) := by
  rw [mul_assoc, gamma_cliff b c hbc, mul_neg, mul_assoc]

private theorem gamma_triple_cycle (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) :
    gammaSpin b * gammaSpin c * gammaSpin a = gammaSpin a * gammaSpin b * gammaSpin c := by
  rw [mul_assoc, gamma_cliff c a hac.symm, mul_neg, ← mul_assoc,
    gamma_cliff b a hab.symm, neg_mul, neg_neg, mul_assoc]

/-- Literal coefficient factorization through the four Maxwell and
four Bianchi equations; not a test at one direction or a rank guess. -/
theorem Sfirst_factor (d : CurvDerivative) :
    Sfirst d =
      -(∑ ν, maxwellRows d ν • gammaSpin ν) +
      ∑ t, bianchiRows d t •
        (gammaSpin (tripleFirst t) * gammaSpin (tripleSecond t) * gammaSpin (tripleThird t)) := by
  simp only [Sfirst, maxwellRows, bianchiRows, planeFirst, planeSecond,
    tripleFirst, tripleSecond, tripleThird, Fin.sum_univ_four, Fin.sum_univ_six,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    show (![0, 0, 0, 1, 1, 2] : Fin 6 → Fin 4) 5 = 2 from rfl,
    show (![1, 2, 3, 2, 3, 3] : Fin 6 → Fin 4) 5 = 3 from rfl]
  have h010 : gammaSpin 0 * gammaSpin 1 * gammaSpin 0 = -gammaSpin 1 :=
    gamma_triple_reduce_left 0 1 (by decide)
  have h020 : gammaSpin 0 * gammaSpin 2 * gammaSpin 0 = -gammaSpin 2 :=
    gamma_triple_reduce_left 0 2 (by decide)
  have h030 : gammaSpin 0 * gammaSpin 3 * gammaSpin 0 = -gammaSpin 3 :=
    gamma_triple_reduce_left 0 3 (by decide)
  have h121 : gammaSpin 1 * gammaSpin 2 * gammaSpin 1 = -gammaSpin 2 :=
    gamma_triple_reduce_left 1 2 (by decide)
  have h131 : gammaSpin 1 * gammaSpin 3 * gammaSpin 1 = -gammaSpin 3 :=
    gamma_triple_reduce_left 1 3 (by decide)
  have h232 : gammaSpin 2 * gammaSpin 3 * gammaSpin 2 = -gammaSpin 3 :=
    gamma_triple_reduce_left 2 3 (by decide)
  have h011 : gammaSpin 0 * gammaSpin 1 * gammaSpin 1 = gammaSpin 0 := gamma_triple_reduce_right 0 1
  have h022 : gammaSpin 0 * gammaSpin 2 * gammaSpin 2 = gammaSpin 0 := gamma_triple_reduce_right 0 2
  have h033 : gammaSpin 0 * gammaSpin 3 * gammaSpin 3 = gammaSpin 0 := gamma_triple_reduce_right 0 3
  have h122 : gammaSpin 1 * gammaSpin 2 * gammaSpin 2 = gammaSpin 1 := gamma_triple_reduce_right 1 2
  have h133 : gammaSpin 1 * gammaSpin 3 * gammaSpin 3 = gammaSpin 1 := gamma_triple_reduce_right 1 3
  have h233 : gammaSpin 2 * gammaSpin 3 * gammaSpin 3 = gammaSpin 2 := gamma_triple_reduce_right 2 3
  have h120 : gammaSpin 1 * gammaSpin 2 * gammaSpin 0 = gammaSpin 0 * gammaSpin 1 * gammaSpin 2 :=
    gamma_triple_cycle 0 1 2 (by decide) (by decide)
  have h130 : gammaSpin 1 * gammaSpin 3 * gammaSpin 0 = gammaSpin 0 * gammaSpin 1 * gammaSpin 3 :=
    gamma_triple_cycle 0 1 3 (by decide) (by decide)
  have h230 : gammaSpin 2 * gammaSpin 3 * gammaSpin 0 = gammaSpin 0 * gammaSpin 2 * gammaSpin 3 :=
    gamma_triple_cycle 0 2 3 (by decide) (by decide)
  have h231 : gammaSpin 2 * gammaSpin 3 * gammaSpin 1 = gammaSpin 1 * gammaSpin 2 * gammaSpin 3 :=
    gamma_triple_cycle 1 2 3 (by decide) (by decide)
  have h021 : gammaSpin 0 * gammaSpin 2 * gammaSpin 1 = -(gammaSpin 0 * gammaSpin 1 * gammaSpin 2) :=
    gamma_triple_swap23 0 2 1 (by decide)
  have h031 : gammaSpin 0 * gammaSpin 3 * gammaSpin 1 = -(gammaSpin 0 * gammaSpin 1 * gammaSpin 3) :=
    gamma_triple_swap23 0 3 1 (by decide)
  have h032 : gammaSpin 0 * gammaSpin 3 * gammaSpin 2 = -(gammaSpin 0 * gammaSpin 2 * gammaSpin 3) :=
    gamma_triple_swap23 0 3 2 (by decide)
  have h132 : gammaSpin 1 * gammaSpin 3 * gammaSpin 2 = -(gammaSpin 1 * gammaSpin 2 * gammaSpin 3) :=
    gamma_triple_swap23 1 3 2 (by decide)
  rw [h010, h020, h030, h121, h131, h232, h011, h022, h033, h122, h133, h233,
    h120, h130, h230, h231, h021, h031, h032, h132]
  module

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

