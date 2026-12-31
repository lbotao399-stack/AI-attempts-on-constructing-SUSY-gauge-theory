import PatchGap.Rotate

/-! Recover a single original color by rotating at the tested link. This also fixes the orientation of the output-row coefficients. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualU1GaugeAdmissionU01 Matrix

variable [NeZero n] (g : Site n → SU2) (V : Config n) (z : Coordinate n)

open ActualNativeLocalGapRow851 ActualNativeAdditiveAxialCurl851

variable (x : Coordinate n) {t : ℝ}

omit [NeZero n] in
theorem expand_row (y : Site n) (v : Fin 3 → ℝ) :
    ∑ j, rot ((g x.1.1)⁻¹*g y) x.2 j * v j =
      ∑ i, rot (g x.1.1) i x.2 * ∑ j, rot (g y) i j * v j := by
  simp only [rot_mul,rot_inv,Matrix.mul_apply,Matrix.transpose_apply,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem direct_mix (p : CurlRead n) :
    ∑ j, rot ((g x.1.1)⁻¹*g p.1) x.2 j * dCurv V p j z =
      ∑ i, rot (g x.1.1) i x.2 * ∑ j, rot (g z.1.1) j z.2 *
        dCurv (gauge g V) p i (z.1,j) := by
  rw [expand_row g x p.1 (fun j => dCurv V p j z)]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (derivative_rotate g V z p i)

omit [NeZero n] in
theorem contract (v w : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ)
    (h : ∀ i j, |v i j - w i j| ≤ L i*t) :
    |(∑ i, rot (g x.1.1) i x.2 * ∑ j, rot (g z.1.1) j z.2 * v i j) -
     (∑ i, rot (g x.1.1) i x.2 * ∑ j, rot (g z.1.1) j z.2 * w i j)| ≤
       (3 * ∑ i, L i)*t := by
  rw [← Finset.sum_sub_distrib,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (rot_le _ _ _)).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (L i*t) ?_).trans_eq ?_
  · intro j _
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (rot_le _ _ _)).trans (h i j)
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.expand_row
#print axioms XuGap.PatchGap.direct_mix
#print axioms XuGap.PatchGap.contract
