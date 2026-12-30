import ThermalWords.Modes

/-! Real trace polynomial for the square of the modulus of the finite disk approximation. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SignScalarU01
open Finset HasAntidiagonal
open scoped ComplexConjugate
variable {z : ℂ} {q : ℝ} {d i j : ℕ}

def radius : ℝ := 7/8

def weightMode (i : ℕ) := radicalCoeff i * radius^i

def scalarCut (d : ℕ) (x : ℝ) := 4 *
  ∑ i ∈ range (d+1), ∑ j ∈ range (d+1), weightMode i * weightMode j * mode x (Nat.dist i j)

theorem on_circle (d : ℕ) (z : ℂ) :
    partialRoot d ((radius:ℂ) * z) = ∑ i ∈ range (d+1), (weightMode i:ℂ) * z^i := by
  simp only [partialRoot,weightMode,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,mul_assoc]

theorem mixed_circle (h : ‖z‖ = 1) (i j : ℕ) :
    ((weightMode i:ℂ) * z^i * conj ((weightMode j:ℂ) * z^j)).re =
      weightMode i * weightMode j * mode z.re (Nat.dist i j) := by
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.ofReal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mixed_phase h]

theorem sum_circle (h : ‖z‖ = 1) (d : ℕ) :
    scalarCut d z.re = 4 * ‖partialRoot d ((radius:ℂ) * z)‖^2 := by
  have r (x : ℂ) : ‖x‖^2 = (x * conj x).re := by rw [Complex.mul_conj,Complex.ofReal_re,
    Complex.sq_norm]
  rw [r,on_circle,scalarCut,map_sum,sum_mul]
  simp only [mul_sum,Complex.re_sum,mixed_circle h]

#print axioms ThermalWords.radius
#print axioms ThermalWords.weightMode
#print axioms ThermalWords.scalarCut
#print axioms ThermalWords.on_circle
#print axioms ThermalWords.mixed_circle
#print axioms ThermalWords.sum_circle

end ThermalWords
end
