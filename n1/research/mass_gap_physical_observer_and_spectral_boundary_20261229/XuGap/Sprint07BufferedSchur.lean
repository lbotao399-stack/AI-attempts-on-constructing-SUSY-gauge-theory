import XuGap.Sprint07SpectralRows

/-!
An exact observer test, including singular Gram matrices. We compare the
deficit below τ with the gain strictly above μ. At μ = τ the comparison
is exact for the unmodified energy. Increasing μ discards only the small
positive gains in (τ, μ], without asking that these modes be observable.
-/

noncomputable section
namespace XuGap.Sprint07
open LinearMap
open scoped InnerProductSpace

variable {𝕜 E Y ι : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
  (b : OrthonormalBasis ι 𝕜 E) (e : ι → ℝ) (τ μ : ℝ) (B : E →ₗ[𝕜] Y)

/-- Buffered form on the actual kernel, in squared-energy coordinates. -/
def Buffered : Prop :=
  ∀ x, B x = 0 → ‖rows b (loss e τ) x‖ ≤ ‖rows b (gain e τ μ) x‖

/-- Energy relative to the fixed physical target. -/
def excess (x : E) : ℝ := ∑ i, (e i - τ) * ‖b.repr x i‖^2

theorem exact_excess (x : E) :
    ‖rows b (gain e τ τ) x‖^2 - ‖rows b (loss e τ) x‖^2 = excess b e τ x := by
  rw [rows_norm, rows_norm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_mul]
  by_cases h : τ < e i
  · rw [gain, if_pos h, loss, Real.sq_sqrt (sub_nonneg.mpr h.le),
      Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h.le), zero_pow (by decide : 2 ≠ 0), sub_zero]
  · have he := le_of_not_gt h
    rw [gain, if_neg h, loss, Real.sq_sqrt (sub_nonneg.mpr he),
      zero_pow (by decide : 2 ≠ 0), zero_sub, neg_sub]

theorem exact_kernel_iff : Buffered b e τ τ B ↔ ∀ x, B x = 0 → 0 ≤ excess b e τ x := by
  unfold Buffered
  simp_rw [← exact_excess, sub_nonneg, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem buffer_suffices (hτ : τ ≤ μ) (h : Buffered b e τ μ B) :
    ∀ x, B x = 0 → 0 ≤ excess b e τ x := by
  apply (exact_kernel_iff b e τ B).mp
  intro x hx
  apply (h x hx).trans
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [rows_norm, rows_norm]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : μ < e i
  · rw [gain, if_pos hi, gain, if_pos (hτ.trans_lt hi)]
  · rw [gain, if_neg hi, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 Y]

/-- One linear family simultaneously minimizes inverse-gap mass over all
retained dual rows matching each weighted low direction. -/
def OptimalRows : Prop :=
  ∃ Z : EuclideanSpace 𝕜 ι →ₗ[𝕜] Y, ∀ w,
    Matches b e τ μ w (adjoint B (Z w)) ∧ mass b e τ μ (adjoint B (Z w)) ≤ ‖w‖^2 ∧
    ∀ y, Matches b e τ μ w (adjoint B y) →
      mass b e τ μ (adjoint B (Z w)) ≤ mass b e τ μ (adjoint B y)

theorem optimalRows_of_buffered (hτ : τ ≤ μ) (h : Buffered b e τ μ B) :
    OptimalRows b e τ μ B := by
  obtain ⟨Z, K, hZ⟩ := leastDual B (rows b (loss e τ)) (rows b (gain e τ μ)) h
  refine ⟨Z, fun w => ?_⟩
  obtain ⟨hw, hk, hmin⟩ := hZ w
  obtain ⟨hm, hc⟩ := lift_matched b e τ μ hτ w (K w) _ hw
  refine ⟨hm, hc.trans (pow_le_pow_left₀ (norm_nonneg _) hk 2), fun y hy => ?_⟩
  have hle := hmin y _ (matched_lift b e τ μ hτ w _ hy)
  exact hc.trans ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
    (residual_norm b e τ μ hτ _))

/-- For sufficiency the dual row can be chosen separately in each direction.
The test includes superpositions inside and across degenerate eigenspaces. -/
theorem buffered_of_rows (hτ : τ ≤ μ)
    (h : ∀ w, ∃ y, Matches b e τ μ w (adjoint B y) ∧ mass b e τ μ (adjoint B y) ≤ ‖w‖^2) :
    Buffered b e τ μ B := by
  apply kernelBoundOfDual B (rows b (loss e τ)) (rows b (gain e τ μ))
  intro w
  obtain ⟨y, hy, hm⟩ := h w
  refine ⟨y, _, matched_lift b e τ μ hτ w _ hy, ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rwa [residual_norm b e τ μ hτ]

theorem buffered_schur_iff (hτ : τ ≤ μ) :
    Buffered b e τ μ B ↔ OptimalRows b e τ μ B := by
  refine ⟨optimalRows_of_buffered b e τ μ B hτ, ?_⟩
  rintro ⟨Z, hZ⟩
  exact buffered_of_rows b e τ μ B hτ (fun w => ⟨Z w, (hZ w).1, (hZ w).2.1⟩)

/-- Failure includes the case that no output row can match the chosen
direction, for instance because of a collision at equality. -/
theorem failure_iff :
    (∃ x, B x = 0 ∧ excess b e τ x < 0) ↔
      ∃ w, ∀ y, Matches b e τ τ w (adjoint B y) → ‖w‖^2 < mass b e τ τ (adjoint B y) := by
  classical
  rw [← not_iff_not]
  push_neg
  rw [← exact_kernel_iff]
  constructor
  · intro h w
    obtain ⟨Z, hZ⟩ := optimalRows_of_buffered b e τ τ B le_rfl h
    exact ⟨Z w, (hZ w).1, (hZ w).2.1⟩
  · exact buffered_of_rows b e τ τ B le_rfl

end XuGap.Sprint07

#print axioms XuGap.Sprint07.Buffered
#print axioms XuGap.Sprint07.excess
#print axioms XuGap.Sprint07.exact_excess
#print axioms XuGap.Sprint07.exact_kernel_iff
#print axioms XuGap.Sprint07.buffer_suffices
#print axioms XuGap.Sprint07.OptimalRows
#print axioms XuGap.Sprint07.optimalRows_of_buffered
#print axioms XuGap.Sprint07.buffered_of_rows
#print axioms XuGap.Sprint07.buffered_schur_iff
#print axioms XuGap.Sprint07.failure_iff
