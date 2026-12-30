import XuGap.NestedShell
import XuGap.RootTest

/-!
# One physical inverse independent of energy, radius and sample
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

def halfPlateau : CompactTransfer where
  f k := centerTest.f ((8:ℝ) • k)
  smooth := centerTest.smooth.comp (contDiff_const_smul _)
  compact := centerTest.compact.comp_smul (by norm_num : (8:ℝ) ≠ 0)

theorem halfPlateau_one {k : Momentum} (hk : ‖k‖ ≤ 1/2) : halfPlateau.f k = 1 := by
  apply centerTest_one
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
  linarith

theorem halfPlateau_support : tsupport halfPlateau.f ⊆ {k | ‖k‖ ≤ 1} := by
  apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
  intro k hk
  change ‖k‖ ≤ 1
  by_contra! e
  apply hk
  apply centerTest_zero
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
  linarith

theorem fixed_root_inverse {v : ℂ} (hv : v ≠ 0) {w : Momentum} (hw : ‖w‖ = 1) :
    ∃ d : CompactTransfer, ∀ k : Momentum, ‖k‖ ≤ 1/2 →
      d.test k * rootFactor v ⟪k,w⟫_ℝ = 1 := by
  have h (k : Momentum) (hk : k ∈ tsupport halfPlateau.f) : |⟪k,w⟫_ℝ| ≤ 1 := by
    refine (abs_real_inner_le_norm k w).trans ?_
    rw [hw,mul_one]
    exact halfPlateau_support hk
  obtain ⟨d,_,_,he⟩ := halfPlateau.divide hv w h
  refine ⟨d,fun k hk => ?_⟩
  rw [mul_comm]
  exact (congrArg (fun g : CompactTransfer => g.f k) he).trans (halfPlateau_one hk)

theorem rescaled_root (w k : Momentum) {τ : ℝ} (h : 0 < τ) :
    ⟪τ⁻¹ • k, τ • w⟫_ℝ = ⟪k,w⟫_ℝ := by
  rw [real_inner_smul_left,real_inner_smul_right,inv_mul_cancel_left₀ h.ne']

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {A : Momentum → Y} {E : ℝ} {w : Momentum} {v : ℂ}

theorem TransferBand.unroot (T : TransferBand E A) (a : RegularBand A)
    {d : CompactTransfer} (hd : ∀ k : Momentum, ‖k‖ ≤ 1/2 →
      d.test k * rootFactor v ⟪k,w⟫_ℝ = 1)
    (he : E ≤ 1/8) (χ : CompactTransfer) {τ : ℝ} (ht : 0 < τ) :
    shellRead d.test 1 (fun x => T.shift x (shellRead (χ.root v (τ • w)).test τ A)) =
      shellRead χ.test τ A := by
  apply T.multiplier a
  intro k hk
  change d.test k * (rootFactor v ⟪τ⁻¹ • k,τ • w⟫_ℝ * χ.test (τ⁻¹ • k)) = _
  rw [rescaled_root _ _ ht,← mul_assoc,hd k (by linarith),one_mul]

end XuGap
