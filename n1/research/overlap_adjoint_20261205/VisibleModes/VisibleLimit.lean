import VisibleModes.VisibleSignal

/-! A moving prescription. The price and width may vary without
a uniform plateau constant. The event retains the original total
weight of the roster and has strictly positive vacuum probability. -/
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

theorem visible_signal_limit [NeZero n] (P w : ℕ → ℝ) {g : ℝ} (hg : 0 < g)
    (data : ∀ᶠ N in atTop, 0 < (S N).rho ∧ (S N).mass < 1 ∧
      (Y N).budget (P N) ∧ (Y N).signal g)
    (err : Tendsto (fun N => ∫ ω, (Y N).error (b N) ω ∂(Y N).seaLaw) atTop (𝓝 0))
    (rate : Tendsto (fun N => w N * visible_price n (P N) (S N).rho) atTop (𝓝 0))
    (hw : ∀ᶠ N in atTop, 0 ≤ w N) :
    ∀ r < g, ∀ᶠ N in atTop, ∃ z : ι N → ℂ,
      (∀ i, ‖z i‖ ≤ 1) ∧ MeasurableSet (((Y N).reweight z).hit (b N)) ∧
      r < (∫ ω in ((Y N).reweight z).hit (b N), (Y N).weight ω ∂(Y N).seaLaw) ∧
      w N < (Y N).seaLaw.real (((Y N).reweight z).hit (b N)) ∧
      ∀ c ≥ b N, ∀ {J : Type} [Fintype J] (B : Ω N → Matrix J (S N).reference.slots ℂ),
        (∀ ω ∈ ((Y N).reweight z).hit (b N), (B ω).rank < n) →
        ∀ (G : Ω N → Matrix (S N).reference.slots J ℂ) (p : ℝ), 0 < p →
          (∫⁻ ω, (ENNReal.ofReal ‖visible_det (visible_cut (S N) ((Y N).draw.links ω) c)
            (B ω) (G ω)‖)^(-p) ∂(Y N).seaLaw) = ⊤ := by
  intro r hr
  filter_upwards [data,hw,err.eventually_lt_const (sub_pos.mpr hr),
    err.eventually_lt_const (half_pos hg),rate.eventually_lt_const (half_pos hg)]
    with N h hn he he' hw'
  obtain ⟨z,hz,hm,hp⟩ := (Y N).support h.1 h.2.2.1 h.2.2.2 (b N)
  have a := (lt_sub_comm.mp he).trans_le hm
  have d : g/2 < g - (∫ ω, (Y N).error (b N) ω ∂(Y N).seaLaw) := by linarith
  have j := d.trans_le hp
  have f := pos_of_mul_pos_right ((half_pos hg).trans j) measureReal_nonneg
  have t := lt_of_mul_lt_mul_right (hw'.trans j) f.le
  refine ⟨z,hz,((Y N).reweight z).hit_borel _,a,t,?_⟩
  intro c hc J _ B hs G p hi
  exact ((Y N).reweight z).inverse h.1 h.2.1 hc (hn.trans_lt t) B hs G hi

#print axioms XuGap.visible_signal_limit
end XuGap
