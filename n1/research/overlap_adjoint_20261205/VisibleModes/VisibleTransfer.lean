import VisibleModes.VisibleObstruction

/-! The bad bare-link event transfers to an arbitrary draw. At
fixed degree its probability beats every fixed column exponential
under the displayed moving-plateau hypotheses. -/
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

theorem visible_bare_probability [NeZero n] (P w : ℕ → ℝ) {g : ℝ} (hg : 0 < g)
    (data : ∀ᶠ N in atTop, 0 < (S N).rho ∧ (S N).mass < 1 ∧
      (Y N).budget (P N) ∧ (Y N).signal g)
    (err : Tendsto (fun N => ∫ ω, (Y N).error (b N) ω ∂(Y N).seaLaw) atTop (𝓝 0))
    (rate : Tendsto (fun N => w N * visible_price n (P N) (S N).rho) atTop (𝓝 0))
    (hw : ∀ᶠ N in atTop, 0 ≤ w N) :
    ∀ᶠ N in atTop, w N < (visible_gauge (S N)).real (visible_many (S N) (b N) n) := by
  filter_upwards [data,visible_signal_limit Y b P w hg data err rate hw 0 hg] with N hn hz
  obtain ⟨z,_,_,_,h,_⟩ := hz
  exact h.trans_le (((Y N).reweight z).bare hn.1 hn.2.1 _)

theorem visible_selected [NeZero n] (P L u : ℕ → ℝ) {g : ℝ} (hg : 0 < g)
    (data : ∀ᶠ N in atTop, 0 < (S N).rho ∧ (S N).mass < 1 ∧
      (Y N).budget (P N) ∧ (Y N).signal g)
    (err : Tendsto (fun N => ∫ ω, (Y N).error (b N) ω ∂(Y N).seaLaw) atTop (𝓝 0))
    (onset : ∀ᶠ N in atTop, 1 < L N ∧ 0 ≤ u N ∧
      ‖(L N)^(-((1/((N:ℝ)+1))*u N)) * visible_price n (P N) (S N).rho‖ ≤ 1/((N:ℝ)+1))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N in atTop, (L N)^(-(c*u N)) <
      (visible_gauge (S N)).real (visible_many (S N) (b N) n) := by
  refine visible_bare_probability Y b P _ hg data err (visible_diagonal_rate L u _ onset hc) ?_
  filter_upwards [onset] with N h
  exact Real.rpow_nonneg (zero_lt_one.trans h.1).le _

theorem visible_new_inverse {Ω : Type*} [MeasurableSpace Ω] (s : ActualU1ResidualStage)
    {b c : ℝ} (hc : b ≤ c) (hp : 0 < (visible_gauge s).real (visible_many s b n))
    (D : SeaDraw s.reference Ω) {J : Type} [Fintype J]
    (B : Ω → Matrix J s.reference.slots ℂ)
    (hr : ∀ ω, D.links ω ∈ visible_many s b n → (B ω).rank < n)
    (G : Ω → Matrix s.reference.slots J ℂ) {p : ℝ} (hi : 0 < p) :
    (∫⁻ ω, (ENNReal.ofReal ‖visible_det (visible_cut s (D.links ω) c)
      (B ω) (G ω)‖)^(-p) ∂PositiveHistory.sea s.reference D.law D.links s.mass) = ⊤ := by
  have m := visible_many_borel s b n
  refine visible_infinite _ (D.measurable m) ?_ _
    (fun ω h => visible_bare_singular s hc _ h (B ω) (hr ω h) (G ω)) hi
  rw [Measure.real,visible_pullback s D m]
  exact hp

#print axioms XuGap.visible_bare_probability
#print axioms XuGap.visible_selected
#print axioms XuGap.visible_new_inverse
end XuGap
