import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! The centered first lift in proofs/lift.md. Complex Hilbert spaces are
regarded as real by restriction of scalars. No bound on the dimension. -/

namespace CompactGauge
open scoped InnerProductSpace

/-- Squared form of the transported-cell comparison, without unit vectors.
The hypotheses are the cell estimate, the Wilson energy, the spectral
interval estimate and the polar identity after Cauchy–Schwarz. -/
theorem centered_gap {n e q d s y w : ℝ}
    (hn : 0 ≤ n)
    (cell : n^2 ≤ q^2 + (e + n / 16)^2)
    (edges : e^2 ≤ 2 * w)
    (interval : s^2 + 7 * (7071/10000) * n^2 ≤ (7 + 7071/10000) * y)
    (polar : w ≤ n^2 - y + 2 * d * s) :
    n^2 / 95 ≤ d^2 + q^2 := by
  have lower : (15/16)^2 * n^2 ≤ 2 * w + q^2 := by
    rcases le_total e (15/16 * n) with h | h
    · linarith only [cell, edges, mul_le_mul_of_nonneg_right h hn]
    · have h' : 0 ≤ e + 15/16 * n := by linarith
      linarith only [edges, sq_nonneg q, mul_le_mul_of_nonneg_right h h']
  linarith only [lower, interval, polar, sq_nonneg n, sq_nonneg q,
    sq_nonneg ((7 + 7071/10000)*d - s)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A dimension-free inverse estimate including existence for a finite mesh. -/
theorem inverse_of_form [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] E)
    (form : ∀ v, ‖v‖^2 / 95 ≤ ⟪v, L v⟫_ℝ) :
    ∃ G : E →ₗ[ℝ] E, (∀ v, G (L v) = v) ∧ (∀ v, L (G v) = v) ∧
      ∀ v, ‖G v‖ ≤ 95 * ‖v‖ := by
  have bound (v : E) : ‖v‖ ≤ 95 * ‖L v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
    linarith only [form v, real_inner_le_norm v (L v)]
  have inj : Function.Injective L := by
    intro v w h
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    simpa only [map_sub, h, sub_self, norm_zero, mul_zero] using bound (v-w)
  let f := LinearEquiv.ofBijective L ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  have right (v : E) : L (f.symm v) = v := f.apply_symm_apply v
  refine ⟨f.symm.toLinearMap, f.symm_apply_apply, right, ?_⟩
  intro v
  change ‖f.symm v‖ ≤ 95 * ‖v‖
  exact (bound _).trans (le_of_eq (congrArg (fun x : E => 95 * ‖x‖) (right v)))

/-- From microscopic forms to both lifted inverses. The physical Dirac
operator may have a kernel. The auxiliary mass has no upper cutoff here. -/
theorem lifted_inverses [FiniteDimensional ℝ E]
    (L Ladj : E →ₗ[ℝ] E) (m : ℝ) (hm : 0 ≤ m)
    (e q d s y w : E → ℝ)
    (cell : ∀ v, ‖v‖^2 ≤ (q v)^2 + (e v + ‖v‖ / 16)^2)
    (edges : ∀ v, (e v)^2 ≤ 2 * w v)
    (interval : ∀ v, (s v)^2 + 7 * (7071/10000) * ‖v‖^2 ≤ (7 + 7071/10000) * y v)
    (polar : ∀ v, w v ≤ ‖v‖^2 - y v + 2 * d v * s v)
    (contraction : ∀ v, (d v)^2 ≤ ‖v‖^2)
    (mass : ∀ v, ⟪v, L v⟫_ℝ = (d v)^2 + m * (‖v‖^2 - (d v)^2) + (q v)^2)
    (adjoint : ∀ u v, ⟪u, Ladj v⟫_ℝ = ⟪L u, v⟫_ℝ) :
    ∀ T : E →ₗ[ℝ] E, T = L ∨ T = Ladj →
      (∀ v, ‖v‖^2 / 95 ≤ ⟪v, T v⟫_ℝ) ∧
      ∃ G : E →ₗ[ℝ] E, (∀ v, G (T v) = v) ∧ (∀ v, T (G v) = v) ∧
        ∀ v, ‖G v‖ ≤ 95 * ‖v‖ := by
  have form (v : E) : ‖v‖^2 / 95 ≤ ⟪v, L v⟫_ℝ := by
    rw [mass]
    have h := centered_gap (norm_nonneg v) (cell v) (edges v) (interval v) (polar v)
    linarith only [h, mul_nonneg hm (sub_nonneg.mpr (contraction v))]
  intro T ht
  have h (v : E) : ‖v‖^2 / 95 ≤ ⟪v, T v⟫_ℝ := by
    rcases ht with rfl | rfl
    · exact form v
    · rw [adjoint, real_inner_comm]
      exact form v
  exact ⟨h, inverse_of_form T h⟩

end CompactGauge
