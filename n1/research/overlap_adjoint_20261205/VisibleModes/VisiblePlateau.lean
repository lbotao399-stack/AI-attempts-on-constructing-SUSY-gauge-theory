import VisibleModes.VisibleDet

/-! Quantifiers on a fixed plateau. The same hit event gives
strictly more than each proposed exponential exceptional allowance.
The statement about moments quantifies over the observer afterwards. -/
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {ι : ℕ → Type} [∀ N, Fintype (ι N)] {n : ℕ}
    {S : ℕ → ActualU1ResidualStage} (Y : ∀ N, VisibleFamily (S N) n (Ω N) (ι N))
    (b : ℕ → ℝ)
open scoped ENNReal

variable {g θ L C M : ℝ} (ht : 0 < θ) (hθ : θ < 1) (hL : 1 < L) (hg : 0 < g)
    (h : ∀ r < g, ∀ᶠ N : ℕ in atTop, r < ‖∫ ω, (Y N).source ω ∂(Y N).seaLaw‖)
    (data : ∀ᶠ N : ℕ in atTop, (S N).rho = sea_rho L θ N ∧
      (Y N).budget (C*(1+(N:ℝ))^M))
    (e : Tendsto (fun N => ∫ ω, ((Y N).source ω - (Y N).low (b N) ω) ∂(Y N).seaLaw)
      atTop (𝓝 0))
include ht hθ hL hg h data e

theorem visible_plateau {c : ℝ} (hc : 0 < c) (D J K : ℝ) :
    ∀ᶠ N : ℕ in atTop, D * ((1+(N:ℝ))^J * (sea_rho L θ N)^(-K) * L^(-(c*(sea_u θ N:ℝ))))
      < (Y N).seaLaw.real ((Y N).hit (b N)) := by
  refine visible_prob_limit Y b h (fun N => C*(1+(N:ℝ))^M) _ hg ?_ e ?_
  · filter_upwards [data] with N p
    exact ⟨p.1.symm ▸ sea_rho_pos hL θ N,p.2⟩
  · have r := (visible_rate ht hθ hL hc n C M J K).const_mul D
    rw [mul_zero] at r
    refine r.congr' ?_
    filter_upwards [data] with N p
    rw [p.1,mul_assoc D]

theorem visible_exponential {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, L^(-(c*(sea_u θ N:ℝ))) < (Y N).seaLaw.real ((Y N).hit (b N)) := by
  simpa only [neg_zero,Real.rpow_zero,one_mul] using
    visible_plateau Y b ht hθ hL hg h data e hc 1 0 0

theorem visible_plateau_inverse [NeZero n] (hm : ∀ᶠ N : ℕ in atTop, (S N).mass < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ c ≥ b N, ∀ {J : Type} [Fintype J]
      (B : Ω N → Matrix J (S N).reference.slots ℂ),
      (∀ ω ∈ (Y N).hit (b N), (B ω).rank < n) →
      ∀ (G : Ω N → Matrix (S N).reference.slots J ℂ) (p : ℝ), 0 < p →
        (∫⁻ ω, (ENNReal.ofReal ‖visible_det (visible_cut (S N) ((Y N).draw.links ω) c)
          (B ω) (G ω)‖)^(-p) ∂(Y N).seaLaw) = ⊤ := by
  filter_upwards [data,hm,visible_exponential Y b ht hθ hL hg h data e zero_lt_one]
    with N u v w
  intro c hc J _ B hs G p hi
  exact (Y N).inverse (u.1.symm ▸ sea_rho_pos hL θ N) v hc
    ((Real.rpow_pos_of_pos (zero_lt_one.trans hL) _).trans w) B hs G hi

#print axioms XuGap.visible_plateau
#print axioms XuGap.visible_exponential
#print axioms XuGap.visible_plateau_inverse
end XuGap
