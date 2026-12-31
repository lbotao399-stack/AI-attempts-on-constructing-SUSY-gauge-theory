import ChargeLimit.FlatIntegral

/-! The word estimate along the same radii used for the current.
It is enough to have positivity for the sum of the two orders. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}

def WordBound (p K : ℕ) (B : ℝ → ℝ → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ s, 1 ≤ s → Hankel (B (s^p)) →
    ∀ t, s⁻¹ ≤ t → B (s^p) t ≤ L*s^K

lemma word_scale (χ : Profile) (D : ℝ) (p : ℕ) (hs : 1 ≤ s) :
    mass (scale χ (s^p)) * (D*(s⁻¹)^(3*p)) = mass χ * D := by
  have hp := zero_lt_one.trans_le hs
  rw [scale_mass _ (pow_pos hp _),inv_pow,← pow_mul,Nat.mul_comm p 3]
  field_simp

lemma window_data (hc : Continuous χ) (hk : HasCompactSupport χ) (hr : 0 < R) :
    Continuous (scale χ R) ∧ HasCompactSupport (scale χ R) :=
  ⟨hc.comp (show Continuous (fun z : Space => R⁻¹ • z) by fun_prop),
    hk.comp_smul (inv_ne_zero hr.ne')⟩

theorem WordKernel.bound (d : WordKernel j K (3*p) ρ C D) (hp : 0 < p)
    (hc : Continuous χ) (hk : HasCompactSupport χ) : WordBound p K (panel χ j) := by
  obtain ⟨L,hL⟩ := hc.bounded_above_of_compact_support hk
  let F := volume.real (nearBall ρ) * (L*((2^(3*p)-1)*C))
  refine ⟨|F| + |mass χ * D|,by positivity,fun s hs q t ht => ?_⟩
  have h₀ := zero_lt_one.trans_le hs
  obtain ⟨h₁,h₂⟩ := window_data hc hk (pow_pos h₀ p)
  have hb (z : Space) : |scale χ (s^p) z| ≤ L := by
    simpa only [Real.norm_eq_abs,scale] using hL ((s^p)⁻¹ • z)
  have hh : s⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨inv_pos.mpr h₀,inv_le_one_of_one_le₀ hs⟩
  have he := d.extrapolate h₁ h₂ hb hh ht (by positivity) q
  rw [inv_inv,word_scale χ D p hs] at he
  refine he.trans ?_
  rw [add_mul]
  refine add_le_add ?_ ((le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hs)))
  exact (show _ = F*s^K by dsimp [F]; ring).trans_le
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

end ChargeLimit.Flat
