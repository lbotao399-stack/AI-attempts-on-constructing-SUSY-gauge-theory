import Su2Weighted.Conjugate

/-! The slope is measured at the actual positive links. Reversing a signed edge uses the same bound. -/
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

variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]

theorem one_row (f : I → ℝ) (g : J → ℝ) (A : Matrix I J ℂ)
    (p : I → J) (hs : ∀ i j, A i j ≠ 0 → g j = g (p i))
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (hp : ∀ i, |f i - g (p i)| ≤ t) :
    ‖weight f g A - A‖ ≤ 2*t*‖A‖ := by
  let d := fun i => (Real.exp (f i - g (p i)) : ℂ) - 1
  have he : weight f g A - A = Matrix.diagonal d * A := by
    ext i j
    rw [Matrix.sub_apply,entry,Matrix.diagonal_mul]
    by_cases hz : A i j = 0
    · simp only [hz,mul_zero,sub_zero]
    rw [hs _ _ hz]
    dsimp only [d]
    rw [sub_mul,one_mul]
  rw [he]
  apply (Matrix.l2_opNorm_mul _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply ActualU1MatrixSpectralU01.diagonal_norm_le _ _ (by positivity)
  intro i
  dsimp only [d]
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (Real.abs_exp_sub_one_le ((hp i).trans h₁)).trans
    (mul_le_mul_of_nonneg_left (hp i) (by norm_num))

def slots (f : Site n → ℝ) (i : Slot n) := f i.1

theorem slots_neg (f : Site n → ℝ) : slots (-f) = -slots f := rfl

theorem spin (f : Site n → ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    weight (slots f) (slots f) (liftSpin M) = liftSpin M := by
  ext i j
  rw [entry]
  by_cases h : i.1 = j.1 <;> simp [liftSpin,h,slots]

variable [NeZero n] {f : Site n → ℝ} {t : ℝ}

def Slope (t : ℝ) (f : Site n → ℝ) : Prop :=
  ∀ x μ, |f x - f (advance x μ)| ≤ t

theorem Slope.neg (hf : Slope t f) : Slope t (-f) := by
  intro x μ
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact hf x μ

theorem hop (U : Config n) (μ : Fin 4) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (hf : Slope t f) :
    ‖weight (slots f) (slots f) (shift U μ) - shift U μ‖ ≤ 2*t := by
  have hs := one_row (slots f) (slots f) (shift U μ)
    (fun i => (advance i.1 μ,i.2)) (by
      intro i j hij
      by_cases hj : j.1 = advance i.1 μ
      · exact congrArg f hj
      exact (hij (by simp [shift,hj])).elim) h₀ h₁ (fun i => hf i.1 μ)
  rwa [ActualU1MatrixSpectralU01.unitary_norm _ (actual_shift_unitaryL U μ),mul_one] at hs

theorem return_hop (U : Config n) (μ : Fin 4) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (hf : Slope t f) :
    ‖weight (slots f) (slots f) (star (shift U μ)) - star (shift U μ)‖ ≤ 2*t := by
  have h := hop U μ h₀ h₁ hf.neg
  rw [slots_neg] at h
  have e : weight (slots f) (slots f) (star (shift U μ)) - star (shift U μ) =
      (weight (-slots f) (-slots f) (shift U μ) - shift U μ)ᴴ := by
    rw [Matrix.conjTranspose_sub, ← dagger]
    rfl
  rw [e,Matrix.l2_opNorm_conjTranspose]
  exact h

end XuGap.Su2Construction.Weighted
end
