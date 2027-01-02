import SelectedSector.Common

/-! A real one-sided test on finite complex word combinations.
No chosen basis in a pure sector, uniform cutoff in the word
length, or finite-volume Hilbert-space positivity is required. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {F : ContinuumFields S.resolution (Bool × W)}

def blockForm (T : H →L[ℂ] H) (b : ℝ) (x y : H) : ℝ :=
  b * (‖x‖^2 + ‖y‖^2) - 2 * (⟪x,T y⟫_ℂ).re

omit [CompleteSpace H] in
theorem panel_bound {b : ℝ} (hb : 0 < b) (T : H →L[ℂ] H)
    (a : ℕ → H) (hd : Dense (↑(Submodule.span ℂ (range a)) : Set H))
    (h : ∀ i j : ℕ →₀ ℂ, 0 ≤ blockForm T b
      (Finsupp.linearCombination ℂ a i) (Finsupp.linearCombination ℂ a j)) :
    ‖T‖ ≤ b := by
  rw [← Finsupp.range_linearCombination] at hd
  have d : DenseRange (Finsupp.linearCombination ℂ a) := hd
  have all (x y : H) : 0 ≤ blockForm T b x y := by
    unfold blockForm
    refine d.induction_on x (isClosed_le continuous_const (by fun_prop)) fun i => ?_
    refine d.induction_on y (isClosed_le continuous_const (by fun_prop)) fun j => ?_
    exact h i j
  apply ContinuousLinearMap.opNorm_le_bound T hb.le
  intro y
  have e := all (T y) ((b:ℂ) • y)
  rw [blockForm,map_smul,inner_smul_right,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,norm_smul,Complex.norm_real,Real.norm_of_nonneg hb.le] at e
  rw [show (⟪T y,T y⟫_ℂ).re = ‖T y‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) (T y)] at e
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb.le (norm_nonneg _))).mp
  apply le_of_mul_le_mul_left _ hb
  linarith only [e]

omit [CompleteSpace H] in
theorem panel_positive {b : ℝ} {T : H →L[ℂ] H} (h : ‖T‖ ≤ b) (x y : H) :
    0 ≤ blockForm T b x y := by
  have h0 : 0 ≤ b := (norm_nonneg _).trans h
  have e : (⟪x,T y⟫_ℂ).re ≤ ‖x‖ * (b * ‖y‖) :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((T.le_opNorm y).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)))
  unfold blockForm
  linarith only [e,mul_nonneg h0 (sq_nonneg (‖x‖-‖y‖))]

#print axioms XuGap.SelectedSector.blockForm
#print axioms XuGap.SelectedSector.panel_bound
#print axioms XuGap.SelectedSector.panel_positive
end XuGap.SelectedSector
