import XuGap.Sprint26ResidualGram
import Mathlib.Tactic.FieldSimp

/-!
# Sampling without an orthonormality assumption

The entry estimate has the arguments of MagneticGrid.closeGram. We keep
the sharp cardinality factor in passing to a quadratic form.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

open scoped BigOperators ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {v : ι → E} {r c β : ℝ}

omit [FiniteDimensional ℂ E] in
theorem sample_quadratic (hr : 0 ≤ r)
    (gram : ∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ‖ ≤ r)
    (a : ι → ℂ) :
    (1 - Fintype.card ι * r) * (∑ i, ‖a i‖^2) ≤ ‖∑ i, a i • v i‖^2 := by
  let w := ∑ i, a i • v i
  let p := ∑ i, ‖a i‖
  have read (i : ι) : ‖a i - ⟪v i,w⟫_ℂ‖ ≤ p*r := by
    have e : a i - ⟪v i,w⟫_ℂ =
        ∑ j, a j * ((if i = j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ) := by
      simp [w, inner_sum, inner_smul_right, mul_sub, Finset.sum_sub_distrib]
    rw [e, show p = ∑ i, ‖a i‖ from rfl, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (gram i j) (norm_nonneg _)
  have row (i : ι) :
      ‖a i‖^2 - (⟪a i • v i,w⟫_ℂ).re ≤ ‖a i‖ * (p*r) := by
    have e := Complex.re_le_norm (conj (a i) * (a i - ⟪v i,w⟫_ℂ))
    rw [norm_mul, Complex.norm_conj, mul_sub, Complex.sub_re, Complex.conj_mul'] at e
    rw [inner_smul_left]
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at e
    exact e.trans (mul_le_mul_of_nonneg_left (read i) (norm_nonneg _))
  have total := Finset.sum_le_sum (s:=Finset.univ) fun i _ => row i
  rw [Finset.sum_sub_distrib, ← Complex.re_sum, ← sum_inner, ← Finset.sum_mul] at total
  have eq : (⟪w,w⟫_ℂ).re = ‖w‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  change (∑ i, ‖a i‖^2) - (⟪w,w⟫_ℂ).re ≤ p * (p*r) at total
  rw [eq] at total
  have h : p^2 ≤ Fintype.card ι * (∑ i, ‖a i‖^2) := by
    simpa [p] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : ι => (1:ℝ)) (fun i => ‖a i‖)
  change _ ≤ ‖w‖^2
  linarith only [total, mul_le_mul_of_nonneg_right h hr]

omit [FiniteDimensional ℂ E] in
theorem sample_rank (hr : 0 ≤ r) (small : Fintype.card ι * r < 1)
    (gram : ∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ‖ ≤ r) :
    finrank ℂ (span ℂ (Set.range v)) = Fintype.card ι := by
  apply finrank_span_eq_card
  rw [Fintype.linearIndependent_iff]
  intro a hz i
  have h := sample_quadratic hr gram a
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  have q := nonpos_of_mul_nonpos_right h (sub_pos.mpr small)
  have e := (Finset.single_le_sum (f := fun j => ‖a j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans q
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _)))

omit [Fintype ι] in
/-- Entry error after projection is the Riemann Gram error plus a product
of residuals. Neither an entrywise linear loss nor a basis change is used. -/
theorem sampled_projection_entries {T : E →ₗ[ℂ] E} (hc : 0 < c) (hb : 0 ≤ β)
    (gap : ∀ z ∈ (LinearMap.ker T)ᗮ, c * ‖z‖ ≤ ‖T z‖)
    (gram : ∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ‖ ≤ r)
    (res : ∀ i, ‖T (v i)‖ ≤ β) (i j : ι) :
    ‖(if i = j then (1:ℂ) else 0) -
      ⟪pr (LinearMap.ker T) (v i), pr (LinearMap.ker T) (v j)⟫_ℂ‖ ≤ r + (β/c)^2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪v i,v j⟫_ℂ _).trans
    (add_le_add (gram i j) ?_)
  rw [div_pow, le_div_iff₀ (pow_pos hc 2), mul_comm, sq β]
  exact (projected_entry hc.le gap _ _).trans
    (mul_le_mul (res i) (res j) (norm_nonneg _) hb)

omit [FiniteDimensional ℂ E] in
/-- Exact counting-norm trial residual factor, with denominators cleared. -/
theorem trial_energy (T : E →ₗ[ℂ] E) (hr : 0 ≤ r)
    (small : Fintype.card ι * r ≤ 1)
    (gram : ∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ‖ ≤ r)
    (res : ∀ i, ‖T (v i)‖ ≤ β) (x : E) (hx : x ∈ span ℂ (Set.range v)) :
    (1 - Fintype.card ι * r) * ‖T x‖^2 ≤ Fintype.card ι * β^2 * ‖x‖^2 := by
  obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun ℂ).mp hx
  have h : ‖T (∑ i, a i • v i)‖ ≤ (∑ i, ‖a i‖) * β := by
    rw [map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (res i) (norm_nonneg _)
  have e := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at e
  have k : (∑ i, ‖a i‖)^2 ≤ Fintype.card ι * (∑ i, ‖a i‖^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : ι => (1:ℝ)) (fun i => ‖a i‖)
  refine (mul_le_mul_of_nonneg_left (e.trans
    (mul_le_mul_of_nonneg_right k (sq_nonneg β))) (sub_nonneg.mpr small)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sample_quadratic hr gram a)
    (show 0 ≤ (Fintype.card ι:ℝ) * β^2 by positivity))
  ring

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.sample_quadratic
#print axioms XuGap.Sprint26.sample_rank
#print axioms XuGap.Sprint26.sampled_projection_entries
#print axioms XuGap.Sprint26.trial_energy
