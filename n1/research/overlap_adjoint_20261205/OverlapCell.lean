import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.NormedSpace.Multilinear.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Overlap cell comparison, Issue 305. Li Botao, operator.
OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
Algebra and norm bounds used in Cell means and Sharp. The gauge
and continuum estimates, including tensor integrability, are inputs.
-/

noncomputable section
namespace Overlap.Cell

theorem cell_floor {l d : ℝ} (edge : (9/10 : ℝ)^2 ≤ l)
    (wilson : l ≤ 14*d + 1/2) : 1/50 ≤ d := by
  linarith

theorem compression_floor {d mass q : ℝ}
    (cell : 1/50 ≤ d) (tail : d ≤ mass + 1/256)
    (binomial : 3/4*mass ≤ q) : 1/100 ≤ q := by
  linarith

theorem filter_tail {p value : ℝ} {r : ℕ} (hp : 0 ≤ p)
    (small : p ≤ 1/16) (binomial : value ≤ (4*p)^r) :
    value ≤ (1/4 : ℝ)^r := by
  exact binomial.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)

section Compression

variable {R : Type*} [NormedRing R] [HasSummableGeomSeries R]

/-- The inverse used on the discarded subspace. This proof does not
commute the spectral polynomial g and the spatial projection Q. -/
theorem compression_inverse (Q g : R)
    (proj : Q * Q = Q) (contract : ‖Q‖ ≤ 1) (gap : ‖Q * g * Q‖ ≤ 99/100) :
    ∃ U : R, U * (1 - g) * Q = Q ∧ ‖U‖ ≤ 100 := by
  let x := Q * g * Q
  have hx : ‖x‖ ≤ 99/100 := gap
  let u := Units.oneSub x (show ‖x‖ < 1 by linarith)
  have hu : (↑u : R) = 1 - x := rfl
  let U := (↑u⁻¹ : R) * Q
  have eqn : (1 - x) * U = Q := by
    rw [← hu]
    unfold U
    rw [← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨U, ?_, ?_⟩
  · have key : Q * (1 - g) * Q = (1 - x) * Q := by
      unfold x
      rw [mul_sub, mul_one, sub_mul, proj, sub_mul, one_mul,
        mul_assoc (Q * g) Q Q, proj]
    unfold U
    rw [mul_assoc _ Q, mul_assoc, key, ← hu,
      ← mul_assoc, Units.inv_mul, one_mul]
  · have h : U = Q + x * U := by
      rw [sub_mul, one_mul] at eqn
      exact (sub_eq_iff_eq_add.mp eqn)
    have u_le : ‖U‖ ≤ ‖Q‖ + (99/100) * ‖U‖ := by
      calc
        ‖U‖ = ‖Q + x * U‖ := congrArg norm h
        _ ≤ ‖Q‖ + ‖x * U‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_left ((norm_mul_le x U).trans
          (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) _
    linarith

omit [HasSummableGeomSeries R] in
theorem cell_support (w g U Q : R) (h : U * (1 - g) * Q = Q) :
    (w * g - w * g * U * (1 - g)) * Q = 0 := by
  rw [sub_mul, mul_assoc (w * g * U), mul_assoc (w * g), ← mul_assoc U, h,
    sub_self]

omit [HasSummableGeomSeries R] in
theorem cell_error (w g U E : R) :
    (w - (w * g - w * g * U * (1 - g))) * E =
     (w + w * g * U) * ((1 - g) * E) := by
  noncomm_ring

omit [HasSummableGeomSeries R] in
theorem cell_zero (w g U E : R) (zero : (1 - g) * E = 0) :
    (w - (w * g - w * g * U * (1 - g))) * E = 0 := by
  rw [cell_error, zero, mul_zero]

omit [HasSummableGeomSeries R] in
theorem cell_height (w g U E : R) {v : ℝ}
    (contraction : ‖g‖ ≤ 1) (bound : ‖U‖ ≤ 100) (cut : ‖(1 - g) * E‖ ≤ v) :
    ‖(w - (w * g - w * g * U * (1 - g))) * E‖ ≤ 101 * ‖w‖ * v := by
  have h1 : ‖w * g‖ ≤ ‖w‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) contraction)
  have h2 : ‖w * g * U‖ ≤ ‖w‖ * 100 :=
    (norm_mul_le _ _).trans (mul_le_mul h1 bound (norm_nonneg _) (norm_nonneg _))
  have h3 : ‖w + w * g * U‖ ≤ 101 * ‖w‖ := by
    linarith [norm_add_le w (w * g * U)]
  rw [cell_error]
  exact (norm_mul_le _ _).trans (mul_le_mul h3 cut (norm_nonneg _) (by positivity))

omit [HasSummableGeomSeries R] in
theorem cell_size (w g U : R) (hg : ‖1 - g‖ ≤ 1) (hu : ‖U‖ ≤ 100) :
    ‖w * g - w * g * U * (1 - g)‖ ≤ 101 * ‖w * g‖ := by
  have h : ‖w * g * U * (1 - g)‖ ≤ ‖w * g * U‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hg)
  have h' := (norm_mul_le (w * g) U).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  linarith [norm_sub_le (w * g) (w * g * U * (1 - g))]

end Compression

section Variation

variable {𝕜 ι κ E F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- One ordered tensor, any finite set of height tuples, no hypothesis
of distinct coordinates within a tuple. The last norm is taken before
the sum, so the estimate can be used under the original integral. -/
theorem tuple_variation (W : ContinuousMultilinearMap 𝕜 (fun _ : ι => E) F)
    (s : Finset κ) (u v : κ → ι → E) (B δ : ℝ)
    (hu : ∀ k ∈ s, ‖u k‖ ≤ B) (hv : ∀ k ∈ s, ‖v k‖ ≤ B)
    (hd : ∀ k ∈ s, ‖u k - v k‖ ≤ δ) :
    ∑ k ∈ s, ‖W (u k) - W (v k)‖ ≤
       s.card * (‖W‖ * Fintype.card ι * B ^ (Fintype.card ι - 1) * δ) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro k hk
  have h : max ‖u k‖ ‖v k‖ ≤ B := max_le (hu k hk) (hv k hk)
  have hb : 0 ≤ B := (norm_nonneg _).trans (hu k hk)
  refine (W.norm_image_sub_le (u k) (v k)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) h _) (by positivity))
    (hd k hk) (norm_nonneg _) (by positivity)

end Variation
end Overlap.Cell

#print axioms Overlap.Cell.cell_floor
#print axioms Overlap.Cell.compression_floor
#print axioms Overlap.Cell.filter_tail
#print axioms Overlap.Cell.compression_inverse
#print axioms Overlap.Cell.cell_support
#print axioms Overlap.Cell.cell_error
#print axioms Overlap.Cell.cell_zero
#print axioms Overlap.Cell.cell_height
#print axioms Overlap.Cell.cell_size
#print axioms Overlap.Cell.tuple_variation
