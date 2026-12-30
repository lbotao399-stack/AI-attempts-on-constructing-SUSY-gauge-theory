import TargetReconstruction.Statements.Charges
import Mathlib.Topology.Baire.CompleteMetrizable

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace TargetReconstruction.Charge
open MeasureTheory Filter Complex Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate FourierTransform
noncomputable section

variable {D H : Type} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bound on all matrix elements from a dense family bounds the vector norm. -/
theorem norm_test (j : D →ₗ[ℂ] H) (hd : DenseRange j) (x : H) {m : ℝ} (hm : 0 ≤ m)
    (hx : ∀ y, ‖⟪j y, x⟫_ℂ‖ ≤ ‖j y‖ * m) : ‖x‖ ≤ m := by
  have hc : IsClosed {z : H | ‖⟪z, x⟫_ℂ‖ ≤ ‖z‖ * m} :=
    isClosed_le (continuous_id.inner continuous_const).norm (continuous_id.norm.mul continuous_const)
  have h : ‖⟪x, x⟫_ℂ‖ ≤ ‖x‖ * m :=
    closure_minimal (Set.range_subset_iff.mpr hx) hc (hd x)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at h
  nlinarith [norm_nonneg x]

/-- Failure of every power bound produces vectors small in one norm with prescribed image size. -/
theorem rescale (J Q : D →ₗ[ℂ] H) (hbad : ∀ C : ℝ, ∃ x, C * ‖J x‖ < ‖Q x‖)
    (k : ℝ) (hk : 0 < k) (n : ℕ) :
    ∃ x, ‖J x‖ ≤ 1 / ((n : ℝ) + 1) ∧ ‖Q x‖ = k := by
  obtain ⟨x, hx⟩ := hbad (k * (n + 1))
  have hp : 0 < ‖Q x‖ := lt_of_le_of_lt (by positivity) hx
  refine ⟨((k / ‖Q x‖ : ℝ) : ℂ) • x, ?_⟩
  rw [map_smul, map_smul, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ k / ‖Q x‖), div_mul_cancel₀ _ hp.ne']
  exact ⟨by field_simp; nlinarith, rfl⟩

/-- An increasing family of norms with closed joint range controls any map with a dense adjoint. -/
theorem baire_bound (J : ℕ → D →ₗ[ℂ] H)
    (hd : DenseRange (J 0)) (hm : ∀ x, Monotone fun n => ‖J n x‖)
    (hc : IsClosed (Set.range fun x n => J n x))
    (Q Qstar : D →ₗ[ℂ] H) (ha : ∀ x y, ⟪Qstar x, J 0 y⟫_ℂ = ⟪J 0 x, Q y⟫_ℂ) :
    ∃ N : ℕ, ∃ C : ℝ, ∀ x, ‖Q x‖ ≤ C * ‖J N x‖ := by
  let S := Set.range fun x n => J n x
  let j : D → S := fun x => ⟨_, x, rfl⟩
  haveI : Nonempty S := ⟨j 0⟩
  haveI := hc.isCompletelyMetrizableSpace
  let K (m : ℕ) : Set S := {z | ∀ x, ‖⟪Qstar x, z.val 0⟫_ℂ‖ ≤ ‖J 0 x‖ * m}
  have hK (m : ℕ) : IsClosed (K m) := by
    unfold K
    rw [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_le
      (continuous_const.inner ((continuous_apply 0).comp continuous_subtype_val)).norm continuous_const
  have hj (x : D) (m : ℕ) : j x ∈ K m ↔ ‖Q x‖ ≤ m := by
    change (∀ y, ‖⟪Qstar y, J 0 x⟫_ℂ‖ ≤ ‖J 0 y‖ * m) ↔ _
    simp_rw [ha]
    exact ⟨norm_test _ hd _ (Nat.cast_nonneg _), fun h y =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))⟩
  have hu : ⋃ m, K m = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨_, x, rfl⟩
    obtain ⟨m, hx⟩ := exists_nat_ge ‖Q x‖
    exact Set.mem_iUnion.mpr ⟨m, (hj x m).mpr hx⟩
  obtain ⟨m, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hK hu
  obtain ⟨_, y, rfl⟩ := z
  have hy : ‖Q y‖ ≤ m := (hj y m).mp (interior_subset hz)
  by_contra! bad
  choose x hx hq using fun n => rescale (J n) Q (bad n) (2 * m + 1) (by positivity) n
  have ht : Tendsto (fun n => j (x n + y)) atTop (𝓝 (j y)) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    have hi : Tendsto (fun n => J i (x n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop i] with n hn
      exact (hm (x n) hn).trans (hx n)
    change Tendsto (fun n => J i (x n + y)) atTop (𝓝 (J i y))
    simpa only [map_add, zero_add] using hi.add (tendsto_const_nhds (x := J i y))
  obtain ⟨n, hn⟩ := (ht.eventually (mem_interior_iff_mem_nhds.mp hz)).exists
  have hn' := (hj (x n + y) m).mp hn
  have hq' := norm_sub_le (Q (x n + y)) (Q y)
  rw [map_add, add_sub_cancel_right, hq] at hq'
  rw [map_add] at hn'
  linarith

end
end TargetReconstruction.Charge
