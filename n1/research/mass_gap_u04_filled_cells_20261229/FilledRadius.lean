import XuGap.FilledBasic

/-!
# Trading the single-group dimension for a uniform price

Use logarithms for the change of scale. In Limits (2) take
t = log M₀,ₗ, H = κ_* t and a = 2 δ t.
-/

noncomputable section
open Real
namespace XuGap.Filled

theorem dimension {Δ δ t k w : ℝ}
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hk : 0 ≤ k)
    (hw : w ≤ Δ * k - 4 * (k - 1)) :
    (w - 4 + (2*k - 1) * δ) * t ≤
      k * ((max (Δ - 4) 0 + 4*δ) * t - 2*δ*t) := by
  rw [show k * ((max (Δ - 4) 0 + 4*δ) * t - 2*δ*t) =
      (k * max (Δ - 4) 0 + 2*k*δ) * t by ring]
  apply mul_le_mul_of_nonneg_right _ ht
  linarith [mul_le_mul_of_nonneg_left (le_max_left (Δ-4) (0 : ℝ)) hk]

theorem local_radius {r ρ H a : ℝ} {k : ℕ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ha : 0 ≤ a)
    (hr' : r ≤ ρ * exp (-H)) (hk : 1 ≤ k) :
    r ^ k * exp (k * (H - a)) ≤ ρ * exp (-a) := by
  have h : 0 ≤ ρ * exp (-a) := mul_nonneg hρ (exp_pos _).le
  calc
    _ ≤ (ρ * exp (-H)) ^ k * exp (k * (H - a)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hr' _) (exp_pos _).le
    _ = (ρ * exp (-a)) ^ k := by
      rw [exp_nat_mul, ← mul_pow, mul_assoc, ← exp_add, show -H + (H - a) = -a by ring]
    _ ≤ (ρ * exp (-a)) ^ 1 := pow_le_pow_of_le_one h
      (mul_le_one₀ hρ' (exp_pos _).le (exp_le_one_iff.mpr <| neg_nonpos.mpr ha)) hk
    _ = _ := pow_one _

variable {Λ ι : Type}

/-- Cover three is the input. Only cover two is charged at the output. -/
theorem same_price (s : Finset ι) (x : ι → Entry Λ) (I : Finset Λ) (n : ℕ)
    {r ρ H a C : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ha : 0 ≤ a)
    (hr' : r ≤ ρ * exp (-H)) (hC : 0 ≤ C)
    (hI : I.Nonempty) (he : ∀ i ∈ s, (x i).labels = I ∧ (x i).cover = n)
    (hc : ∑ i ∈ s, price 1 3 (x i) ≤ C * exp (I.card * (H - a))) :
    ∑ i ∈ s, price r 2 (x i) ≤ C * (ρ * exp (-a)) * exp (-(n : ℝ)) := by
  have h := local_radius hr hρ hρ' ha hr' (Finset.card_pos.mpr hI)
  calc
    _ = r ^ I.card * exp (-(n : ℝ)) * ∑ i ∈ s, price 1 3 (x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rcases he i hi with ⟨h₁, h₂⟩
      unfold price
      rw [h₁, h₂, one_pow, one_mul, ← mul_assoc, mul_assoc (r ^ I.card) (exp (-(n:ℝ))),
        ← exp_add, show -(n : ℝ) + 3 * n = 2 * n by ring]
    _ ≤ r ^ I.card * exp (-(n : ℝ)) * (C * exp (I.card * (H - a))) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = C * (r ^ I.card * exp (I.card * (H - a))) * exp (-(n : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hC) (exp_pos _).le

#print axioms XuGap.Filled.dimension
#print axioms XuGap.Filled.local_radius
#print axioms XuGap.Filled.same_price

end XuGap.Filled
