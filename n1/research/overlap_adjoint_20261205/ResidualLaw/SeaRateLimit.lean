import ResidualLaw.SeaScaledPairs

/-! Rapid convergence of the price of the full cell variation, for
every fixed degree, with any additional fixed polynomial factor. -/
noncomputable section
open Filter Real Topology
namespace XuGap
set_option maxHeartbeats 2600000
variable {θ L : ℝ}

open PositiveHistory

theorem sea_comparison_rapid (ht : 0 < θ) (hθ : θ < 1) (hL : 1 < L)
    {a : ℝ} (ha : 0 < a) (s d : ℕ) (C M J : ℝ) :
    Tendsto (fun N : ℕ => (1+(N:ℝ))^J *
      sea_comparison_rate d (C*(1+(N:ℝ))^M) (sea_rho L θ N)
        (sea_sharp_scale L θ (sea_spacing L a s N) N)) atTop (𝓝 0) := by
  let q := 2*(d-1)+3
  let K := ((d-1:ℕ):ℝ) + 1/2
  let p := J + M * q
  have x := sea_rapid_column ht hθ hL (show (0:ℝ) < 1/8 by norm_num) K p
  have y := sea_rapid_spacing ht hθ hL (show (0:ℝ) < 2/5 by norm_num) ha s K p
  have u := (x.add y).const_mul (((plans d).card:ℝ) * (2*(d:ℝ)) * 3 * C^q)
  rw [add_zero,mul_zero] at u
  refine u.congr' (Eventually.of_forall fun N => ?_)
  dsimp only [p,sea_comparison_rate,sea_sharp_scale]
  rw [Real.rpow_add (by positivity : (0:ℝ) < 1 + (N:ℝ)),
    Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 1 + (N:ℝ)),mul_pow]
  unfold q K
  ring

open MeasureTheory

variable {Ω τ : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, DecidableEq (τ N)]
    {d : ℕ} (S : ℕ → ActualU1ResidualStage) (Y : ∀ N, SeaCells (S N) d (Ω N) (τ N))

def SeaCells.total {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]
    {s : ActualU1ResidualStage} (C : SeaCells s d Ω τ) :=
  ∫ ω, C.variation ω ∂sea s.reference C.draw.law C.draw.links s.mass

theorem sea_cell_limit (ht : 0 < θ) (hθ : θ < 1) (hL : 1 < L)
    {a : ℝ} (ha : 0 < a) (s : ℕ) (C M : ℝ)
    (data : ∀ᶠ N in atTop, (S N).reference.spacing = sea_spacing L a s N ∧
      (S N).rho = sea_rho L θ N ∧ (Y N).Prices (C*(1+(N:ℝ))^M) L θ N) :
    (∀ᶠ N in atTop, Integrable (Y N).variation
      (sea (S N).reference (Y N).draw.law (Y N).draw.links (S N).mass)) ∧
    ∀ J : ℝ, Tendsto (fun N : ℕ => (1+(N:ℝ))^J * (Y N).total) atTop (𝓝 0) := by
  have h : ∀ᶠ N in atTop, Integrable (Y N).variation
        (sea (S N).reference (Y N).draw.law (Y N).draw.links (S N).mass) ∧
      (Y N).total ≤ sea_comparison_rate d (C*(1+(N:ℝ))^M) (sea_rho L θ N)
        (sea_sharp_scale L θ (sea_spacing L a s N) N) := by
    filter_upwards [data,(sea_prescription ht hθ hL ha s).2.1.eventually
      (gt_mem_nhds zero_lt_one)] with N h u
    rw [← h.1,← h.2.1]
    exact (Y N).scaled hL (h.2.1.symm ▸ sea_rho_pos hL θ N)
      (h.2.1.symm ▸ sea_rho_le hL θ N) (h.1.trans_le u.le) h.2.2
  refine ⟨h.mono (fun _ hn => hn.1),fun J => squeeze_zero' ?_ ?_
    (sea_comparison_rapid ht hθ hL ha s d C M J)⟩
  · exact Eventually.of_forall fun N => mul_nonneg (by positivity)
      (integral_nonneg (Y N).nonneg)
  · exact h.mono fun _ hn => mul_le_mul_of_nonneg_left hn.2 (by positivity)

#print axioms XuGap.sea_comparison_rapid
#print axioms XuGap.SeaCells.total
#print axioms XuGap.sea_cell_limit
end XuGap
