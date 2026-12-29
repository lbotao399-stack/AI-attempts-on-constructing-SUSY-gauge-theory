import ResidualLaw.SeaInnerValue

/-! Uniform inner-window limit at the prescribed sea mass. The
spacings need not follow a common geometric schedule for this bound. -/
noncomputable section
open Filter Real Topology
namespace XuGap
set_option maxHeartbeats 2600000
variable {θ L : ℝ}

open PositiveHistory MeasureTheory

theorem sea_inner_identity {ρ : ℝ} (hr : 0 < ρ) (d : ℕ) (P κ : ℝ) :
    sea_inner_rate d P κ ρ =
      ((plans d).card:ℝ) * (d:ℝ) * P^(2*(d-1)+3) *
        ρ^(-(((d-1:ℕ):ℝ)+2)) * κ := by
  rw [sea_inner_rate,Real.rpow_neg hr.le,Real.rpow_add hr,Real.rpow_natCast,Real.rpow_two,
    div_pow,pow_add,pow_mul]
  field_simp
  ring

theorem sea_inner_rate_limit (ht : 0 < θ) (hL : 1 < L) (d : ℕ) (C M J : ℝ) :
    Tendsto (fun N : ℕ => (1+(N:ℝ))^J *
      sea_inner_rate d (C*(1+(N:ℝ))^M) (sea_inner L θ N) (sea_rho L θ N)) atTop (𝓝 0) := by
  let q := 2*(d-1)+3
  let K := ((d-1:ℕ):ℝ)+2
  have u := (sea_inner_rapid ht hL K (J+M*q)).const_mul
    (((plans d).card:ℝ) * (d:ℝ) * C^q)
  rw [mul_zero] at u
  refine u.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [sea_inner_identity (sea_rho_pos hL θ N),
    Real.rpow_add (by positivity : (0:ℝ) < 1 + (N:ℝ)),
    Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 1 + (N:ℝ)),mul_pow]
  unfold q K
  ring

variable {Ω τ : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, DecidableEq (τ N)]
    {d : ℕ} (S : ℕ → ActualU1ResidualStage) (Y : ∀ N, SeaSample (S N) d (Ω N) (τ N))

def SeaSample.total {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]
    {s : ActualU1ResidualStage} (C : SeaSample s d Ω τ) :=
  ∫ ω, C.value ω ∂sea s.reference C.draw.law C.draw.links s.mass

theorem sea_inner_limit (ht : 0 < θ) (hL : 1 < L) (hd : 0 < d) (C M : ℝ)
    (data : ∀ᶠ N in atTop, (S N).rho = sea_rho L θ N ∧
      (Y N).Inner (C*(1+(N:ℝ))^M) (sea_inner L θ N)) :
    (∀ᶠ N in atTop, Integrable (Y N).value
      (sea (S N).reference (Y N).draw.law (Y N).draw.links (S N).mass)) ∧
    ∀ J : ℝ, Tendsto (fun N : ℕ => (1+(N:ℝ))^J * (Y N).total) atTop (𝓝 0) := by
  have h : ∀ᶠ N in atTop, Integrable (Y N).value
        (sea (S N).reference (Y N).draw.law (Y N).draw.links (S N).mass) ∧
      (Y N).total ≤ sea_inner_rate d (C*(1+(N:ℝ))^M) (sea_inner L θ N) (sea_rho L θ N) := by
    filter_upwards [data] with N h
    rw [← h.1]
    exact (Y N).inner_integral hd (h.1.symm ▸ sea_rho_pos hL θ N) (sea_inner_pos hL θ N).le h.2
  refine ⟨h.mono (fun _ hn => hn.1),fun J => squeeze_zero' ?_ ?_
    (sea_inner_rate_limit ht hL d C M J)⟩
  · exact Eventually.of_forall fun N => mul_nonneg (by positivity)
      (integral_nonneg (Y N).nonneg)
  · exact h.mono fun _ hn => mul_le_mul_of_nonneg_left hn.2 (by positivity)

#print axioms XuGap.sea_inner_identity
#print axioms XuGap.sea_inner_rate_limit
#print axioms XuGap.SeaSample.total
#print axioms XuGap.sea_inner_limit
end XuGap
