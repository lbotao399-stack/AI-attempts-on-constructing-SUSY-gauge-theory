import ExteriorRead.Heights

/-! The two-ended scalar along the uncut vector. Control its singular
summands by the Hermitian identity on each side of a singular pair. -/

namespace ExteriorRead
open Matrix
open scoped InnerProductSpace

variable {ι α κ τ : Type} [Fintype ι] [Fintype α] [Fintype κ] [Fintype τ]

theorem one_row (L : Matrix Unit α ℂ) (H : Matrix α α ℂ) (C : Matrix α ι ℂ)
    {m σ : ℝ} (hh : H + Hᴴ = (2 * (m : ℂ)) • (C * Cᴴ))
    (hσ : 0 ≤ σ) (hl : energy L = 1) (hu : energy (L*H) ≤ σ^2) :
    m * ‖asRow (L*C) ()‖^2 ≤ σ := by
  have he : energy (L*C) = ‖asRow (L*C) ()‖^2 := by
    rw [energy, PiLp.norm_sq_eq_of_L2, Fintype.sum_unique]
    rfl
  rw [← he, trace_price L H C hh]
  apply le_of_sq_le_sq _ hσ
  apply (dot_sq _ _).trans
  rwa [hl, mul_one]

theorem paired_norm {a b σ m : ℝ} (hm : 0 ≤ m) (hσ : 0 ≤ σ)
    (ha : m*a^2 ≤ σ) (hb : m*b^2 ≤ σ) :
    m * (σ / (1+σ^2)) * a * b ≤ 1 := by
  have he : m*a*b ≤ σ := by
    have hz := mul_nonneg hm (sq_nonneg (a-b))
    nlinarith
  have hv := mul_le_mul_of_nonneg_left he hσ
  have hp : 0 < 1 + σ^2 := by positivity
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith

variable {R T : ℝ}

noncomputable def value (P : Frame κ ι R) (z : EuclideanSpace ℂ ι) (i : κ) :=
  P.r i * ‖⟪P.v i, z⟫_ℂ‖

theorem value_nonneg (P : Frame κ ι R) (z : EuclideanSpace ℂ ι) (i : κ) :
    0 ≤ value P z i := mul_nonneg (P.nonnegative _) (norm_nonneg _)

theorem scalar_pair (P : Frame κ ι R) (Q : Frame τ ι T)
    (u v : EuclideanSpace ℂ ι) {m σ : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ T)
    (hm : 0 ≤ m) (hσ : 0 ≤ σ) (hu : m*‖u‖^2 ≤ σ) (hv : m*‖v‖^2 ≤ σ) :
    m * (∑ i, ∑ j, σ/(1+σ^2) * value P u i * value Q v j) ≤ R*T := by
  let w := σ / (1 + σ^2)
  have hw : 0 ≤ w := by unfold w; positivity
  calc
    _ = m*w * ((∑ i, value P u i) * (∑ j, value Q v j)) := by
      simp only [w, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ m*w * ((R*‖u‖) * (T*‖v‖)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hm hw)
      exact mul_le_mul (row_sum P u hr) (row_sum Q v ht)
        (Finset.sum_nonneg fun j _ => value_nonneg _ _ j) (by positivity)
    _ = R*T * (m*w * ‖u‖ * ‖v‖) := by ring
    _ ≤ R*T := mul_le_of_le_one_right (mul_nonneg hr ht) (paired_norm hm hσ hu hv)

/-- In the canonical skew frame, the two rows for one term are
the incident row and its paired partner. Both have the same singular value. -/
theorem scalar_sum (P : Frame κ ι R) (Q : Frame τ ι T)
    (u v : α → EuclideanSpace ℂ ι) (σ : α → ℝ)
    (b : κ → τ → ℂ) {m : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ T)
    (hm : 0 ≤ m) (hs : ∀ a, 0 ≤ σ a)
    (hu : ∀ a, m*‖u a‖^2 ≤ σ a) (hv : ∀ a, m*‖v a‖^2 ≤ σ a)
    (hb : ∀ i j, ‖b i j‖ ≤ ∑ a, σ a/(1+(σ a)^2) * value P (u a) i * value Q (v a) j) :
    m * (∑ i, ∑ j, ‖b i j‖) ≤ Fintype.card α * (R*T) := by
  apply (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j) hm).trans
  simp_rw [show ∀ i, (∑ j, ∑ a, σ a/(1+(σ a)^2) * value P (u a) i * value Q (v a) j) =
    ∑ a, ∑ j, σ a/(1+(σ a)^2) * value P (u a) i * value Q (v a) j from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm, Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    scalar_pair P Q (u a) (v a) hr ht hm (hs a) (hu a) (hv a)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

end ExteriorRead

#print axioms ExteriorRead.one_row
#print axioms ExteriorRead.paired_norm
#print axioms ExteriorRead.value
#print axioms ExteriorRead.value_nonneg
#print axioms ExteriorRead.scalar_pair
#print axioms ExteriorRead.scalar_sum
