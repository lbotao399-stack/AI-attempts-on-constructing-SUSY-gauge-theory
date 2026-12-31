import ChargeLimit.FlatGram

/-! The scale in a two by two polarization can be chosen explicitly.
No square root or division by a norm of a possibly null row is used. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}
variable {c d x y z : ℝ} {F : ℝ → ℝ → ℝ}

lemma scale_current (hs : 0 < s) (K : ℕ) (c C : ℝ) :
    (s^(K+1))^2*c*(C / s^(K+2)) = c*C*s^K := by
  rw [pow_succ s K,pow_add s K 2]
  field_simp

lemma scale_both (hs : 0 < s) (K : ℕ) (M : ℝ) :
    2*s^(K+1)*(M/2/s) = M*s^K := by
  rw [pow_succ]
  field_simp

theorem mixed_bound (u : CurrentBound p K A) (v : WordBound p K B) (hc : 0 ≤ c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, 1 ≤ s → ∀ f, MatrixTest c (A (s^p)) (B (s^p)) f →
      ∀ t, s⁻¹ ≤ t → |f t| ≤ M/s := by
  obtain ⟨C,hC,hu⟩ := u
  obtain ⟨L,hL,hv⟩ := v
  refine ⟨(c*C+L)/2,by positivity,fun s hs f q t ht => ?_⟩
  have hp := zero_lt_one.trans_le hs
  have hx := q.both ((inv_pos.mpr hp).trans_le ht) (s^(K+1))
  have ha := mul_le_mul_of_nonneg_left (hu s hs t ht)
    (by positivity : 0 ≤ (s^(K+1))^2*c)
  have he := hx.trans (add_le_add ha (hv s hs q.hankel t ht))
  rw [scale_current hp,← add_mul,← scale_both hp K (c*C+L)] at he
  exact le_of_mul_le_mul_left he (by positivity)

end ChargeLimit.Flat
