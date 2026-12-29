import XuGap.ActualOccupiedCellMoment
set_option maxHeartbeats 1200000
noncomputable section
open scoped BigOperators
namespace XuGap
variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem actualOccupiedCellScaleArithmetic (L c D C : ℝ) (_hL : 0<L) (hc : 0<c)
    (j : ℕ) :
    (C*L^4*D*L^j)*((5/(c/L^2))^j*(8/(c/L^2))^4) =
      (C*D*(5/c)^j*(8/c)^4) * L^(12+3*j) := by
  have he (x : ℝ) : x/(c/L^2)=(x/c)*L^2 := by
    field_simp [hc.ne',_hL.ne']
  rw [he,he,mul_pow,mul_pow,←pow_mul,←pow_mul]
  rw [show 12+3*j = 4+j+2*j+8 by omega,pow_add,pow_add,pow_add]
  ring

/-- The actual fixed-end cell matrix has one roster of internal target
labels per lifted displacement; the refined contour bound already
includes the connected path length weight. This is Curvature(2)'s
uniform L^{12+3j}, not a separate volume assumption. -/
theorem actualOccupiedCellRowScale
    (s : Finset (Fin 4 → ℤ)) (L c D C : ℝ) (hL : 1 ≤ L)
    (hc : 0 < c) (hc1 : c ≤ 1) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (j : ℕ) (hj : j ≤ 2) (f : (Fin 4 → ℤ) → I → ℝ)
    (hcard : (Fintype.card I:ℝ) ≤ C*L^4)
    (hf : ∀ z i, f z i ≤ D*L^j*(1+occupiedCellNorm z)^j *
      Real.exp (-(c/L^2)*occupiedCellNorm z)) :
    ∑ z ∈ s, ∑ i, f z i ≤
      (C*D*(5/c)^j*(8/c)^4) * L^(12+3*j) := by
  have hL0 : 0 < L := by linarith
  have ht : 0 < c/L^2 := by positivity
  have ht1 : c/L^2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hL0)).mpr
    nlinarith [sq_nonneg (L-1)]
  have hMass := actualOccupiedCellMoment s (c/L^2) ht ht1 j hj
  calc
    _ ≤ ∑ z ∈ s, ∑ _i : I, D*L^j*(1+occupiedCellNorm z)^j *
        Real.exp (-(c/L^2)*occupiedCellNorm z) := by
      exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun i _ => hf z i
    _ ≤ ∑ z ∈ s, (C*L^4)*(D*L^j*(1+occupiedCellNorm z)^j *
        Real.exp (-(c/L^2)*occupiedCellNorm z)) := by
      apply Finset.sum_le_sum
      intro z _
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by have hz := occupiedCellNorm_nonnegative z; positivity)
    _ = (C*L^4*D*L^j) *
        ∑ z ∈ s, (1+occupiedCellNorm z)^j * Real.exp (-(c/L^2)*occupiedCellNorm z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ (C*L^4*D*L^j)*((5/(c/L^2))^j*(8/(c/L^2))^4) :=
      mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = _ := actualOccupiedCellScaleArithmetic L c D C hL0 hc j

#print axioms actualOccupiedCellScaleArithmetic
#print axioms actualOccupiedCellRowScale
end XuGap
