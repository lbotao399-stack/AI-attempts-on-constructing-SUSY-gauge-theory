import Su2Fine.Pointwise

/-! Real diagonal conjugation on rectangular kernels, with different exponents on the fine and coarse slots. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I J K : Type} (f : I → ℝ) (g : J → ℝ) (h : K → ℝ)

def weight : Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ where
  toFun A i j := (Real.exp (f i - g j) : ℂ) * A i j
  map_add' A B := by ext; simp [mul_add]
  map_smul' z A := by ext; simp [mul_left_comm]

theorem entry (A : Matrix I J ℂ) (i j) :
    weight f g A i j = (Real.exp (f i - g j) : ℂ) * A i j := rfl

theorem compose [Fintype J] (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    weight f h (A * B) = weight f g A * weight g h B := by
  ext i k
  rw [entry,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [entry,entry,show f i - h k = (f i - g j) + (g j - h k) by ring,
    Real.exp_add,Complex.ofReal_mul]
  ring

theorem identity [DecidableEq I] : weight f f 1 = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [entry,Matrix.one_apply,hij]

theorem dagger (A : Matrix I J ℂ) : weight g f Aᴴ = (weight (-f) (-g) A)ᴴ := by
  ext j i
  rw [entry,Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,entry,star_mul,Complex.star_def,Complex.conj_ofReal,mul_comm,
    Pi.neg_apply,Pi.neg_apply,show -f i - -g j = g j - f i by ring]

theorem transpose (A : Matrix I J ℂ) : weight g f Aᵀ = (weight (-f) (-g) A)ᵀ := by
  ext j i
  simp [entry,show ∀ x y : ℝ, -x - -y = y - x from fun _ _ => by ring]

variable [Fintype I] [DecidableEq I]

theorem power (A : Matrix I I ℂ) (k : ℕ) : weight f f (A ^ k) = (weight f f A) ^ k := by
  induction k with
  | zero => simp only [pow_zero,identity]
  | succ k ih => rw [pow_succ,compose f f,ih,pow_succ]

theorem inverse (A : Matrix I I ℂ) (hA : IsUnit A) :
    weight f f A⁻¹ = (weight f f A)⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_right_inv
  rw [← compose,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),identity]

omit [DecidableEq I] in
theorem series (A : ℕ → Matrix I I ℂ) (hs : Summable A) :
    weight f f (∑' k, A k) = ∑' k, weight f f (A k) :=
  (hs.hasSum.mapL (weight f f).toContinuousLinearMap).tsum_eq.symm

end XuGap.Su2Construction.Weighted
end
