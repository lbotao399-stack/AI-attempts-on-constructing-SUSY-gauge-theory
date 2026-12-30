import ThermalWords.Givens

/-! One exact unitary elimination on a chosen row with a nonzero second entry. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {a z : ℂ}

theorem pair_choice (x y : ℂ) (hy : y ≠ 0) :
    ∃ a z : ℂ, a * star a + z * star z = 1 ∧ x * (-z) + y * a = 0 := by
  let r := Real.sqrt (‖x‖^2 + ‖y‖^2)
  have hh : 0 < ‖x‖^2 + ‖y‖^2 := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (norm_pos_iff.mpr hy))
  have e : (r:ℂ)^2 = x * star x + y * star y := by
    rw [← Complex.ofReal_pow,show r^2 = _ from Real.sq_sqrt hh.le,
      Complex.sq_norm,Complex.sq_norm,Complex.ofReal_add]
    exact congrArg₂ (· + ·) (Complex.mul_conj x).symm (Complex.mul_conj y).symm
  have ne : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hh).ne'
  refine ⟨x/r,y/r,?_,by ring⟩
  rw [star_div₀,star_div₀,show star (r:ℂ) = (r:ℂ) from Complex.conj_ofReal _,
    div_mul_div_comm,
    div_mul_div_comm,← add_div,← e,← pow_two,div_self (pow_ne_zero _ ne)]

theorem eliminate (X : Kernel N) (b : Fin N) (ij : i ≠ j) (nz : X b j ≠ 0) :
    ∃ T : Kernel N, star T * T = 1 ∧
      (∀ r, r ≠ i → r ≠ j → ∀ c, T r c = basisRow r c) ∧
      (∀ c, c ≠ i → c ≠ j → (X*T) b c = X b c) ∧ (X*T) b j = 0 := by
  obtain ⟨a,z,h,q⟩ := pair_choice (X b i) _ nz
  refine ⟨_,turned_unitary ij h,fun _ hi hj => untouched _ _ _ _ hi hj,?_,?_⟩
  · intro c hi hj
    rw [turned,if_neg hi,if_neg hj]
  · rw [turned,if_neg ij.symm,if_pos rfl,q]

#print axioms ThermalWords.pair_choice
#print axioms ThermalWords.eliminate

end ThermalWords
end
