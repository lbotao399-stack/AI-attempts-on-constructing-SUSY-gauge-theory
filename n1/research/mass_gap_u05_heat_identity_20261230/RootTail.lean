import ThermalWords.Triangle

/-! The absolute mass of the nonconstant coefficients telescopes. This controls every discarded term in the square. -/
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

def nonconstant (i : ℕ) := if i = 0 then 0 else |radicalCoeff i|

theorem coeff_step (i : ℕ) :
    nonconstant (i+1) = signCoeff i - signCoeff (i+1) := by
  have e : signCoeff (i+1) ≤ signCoeff i := by
    rw [signCoeff]
    apply mul_le_of_le_one_left (c_nn i)
    exact (div_le_one (by positivity)).mpr (by linarith)
  simp only [nonconstant,Nat.succ_ne_zero,ite_false,radicalCoeff,diffSeq,delay]
  rw [abs_of_nonpos (sub_nonpos.mpr e)]
  ring

theorem mass_telescopes (d : ℕ) :
    ∑ i ∈ range (d+1), nonconstant i = 1 - signCoeff d := by
  induction d with
  | zero => simp [nonconstant,signCoeff]
  | succ d ih =>
    rw [sum_range_succ,ih,coeff_step]
    ring

theorem mass_square (d : ℕ) :
    ∑ p ∈ squareSet d, nonconstant p.1 * nonconstant p.2 ≤ 1 := by
  rw [squareSet,sum_product]
  simp only [← mul_sum,← sum_mul,mass_telescopes]
  nlinarith [c_nn d,c_le d]

theorem pair_tail (hz : ‖z‖ = q) (hq : q ≤ 1) (p : ℕ × ℕ) (hp : p ∈ squareSet d) :
    ‖crossTerm z p - (if p.1+p.2 ≤ d then crossTerm z p else 0)‖ ≤
      nonconstant p.1 * nonconstant p.2 * q^(d+1) := by
  have hn : 0 ≤ q := hz ▸ norm_nonneg _
  split
  · simp only [sub_self,norm_zero]
    unfold nonconstant
    split_ifs <;> positivity
  · rename_i h
    simp only [squareSet,mem_product,mem_range] at hp
    rw [sub_zero,crossTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,norm_pow,hz,
      nonconstant,nonconstant,if_neg (show p.1 ≠ 0 by omega),if_neg (show p.2 ≠ 0 by omega)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hn hq (by omega)) (by positivity)

#print axioms ThermalWords.nonconstant
#print axioms ThermalWords.coeff_step
#print axioms ThermalWords.mass_telescopes
#print axioms ThermalWords.mass_square
#print axioms ThermalWords.pair_tail

end ThermalWords
end
