import ChargeLimit.FSFit

/-! Prediction from a gauge calibration. Every solution gives the signed finite part at the same bare parameter. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}
variable {α : Type} {l : Filter α} {n m : α → ℕ+} {a : ℝ}
variable {b d : α → ℝ} {c g : α → SU2 → ℝ}
open HardStep (matter experiment schurCost)
open Screening (wilsonCost)
variable {w : SU2 → ℝ} {τ σ : α → ℝ} {β : ℝ}
open BoxLaw (Channel Live matterRatio matterShift split_reading live_and_error)
open BoxLaw (Calibration amplitude_bounded amplitude_interval log_period)
open BoxLaw.Channel (gauge signed)
variable {δ B K M Q R : ℝ} {q : α → ℝ}

theorem prediction (h : Calibration w C δ B K M) (hd : 0 < δ) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop) (hz : ∀ᶠ y in l, τ y ≠ 0)
    (ht : Tendsto (fun y => |τ y| * ((n y).val:ℝ)^3) l (𝓝 0))
    (hq : Tendsto (fun y => q y - Q * Real.log (n y).val) l (𝓝 R)) (hQ : C < Q)
    (hb : ∀ᶠ y in l, b y ∈ gauge.solutions w C i j (n y) (τ y) (q y)) :
    (∀ᶠ y in l, Live (b y) w i j (n y) 0 ∧ Live (b y) w i j (n y) (τ y)) ∧
    Tendsto (fun y => b y / Real.log (n y).val) l (𝓝 Q) ∧
    Tendsto (fun y => signed.observed w i j (n y) (τ y) (b y) -
      (Q + 2/(3*Real.pi^2))*Real.log (n y).val) l (𝓝 (R + finitePart i j)) := by
  have ha := amplitude_bounded hn (ht.eventually (ge_mem_nhds zero_lt_one))
  have hg := h.fit_limit hd e hn ha hz gauge (target_slope hn hq)
    (by simpa [BoxLaw.Channel.slope] using hQ)
  obtain ⟨hj,_,hv⟩ := joint h hd e hn hz ht hq hQ
  have hs := (hn.eventually (eventually_ge_atTop 4)).and
    ((amplitude_interval hd hn ha).and (hz.and hb))
  refine ⟨?_,by simpa [BoxLaw.Channel.slope] using hg.2.2 b hb,hv.congr' ?_⟩
  · filter_upwards [hs] with y hy
    exact ((h.ready hy.1 hy.2.1 hy.2.2.1 i j e).2.1 _ hy.2.2.2.1).2
  filter_upwards [hs,hj] with y hy h'
  obtain ⟨hp,h₀,hu⟩ := (h.ready hy.1 hy.2.1 hy.2.2.1 i j e).2.1 _ hy.2.2.2.1
  have hx := ((signed.observed_iff h₀ hu (zero_lt_one.trans_le hp) hy.2.2.1 hy.1 e
    (shifted (q y) i j (n y) (τ y))).mpr ((h'.1.symm ▸ hy.2.2.2 :
      b y ∈ signed.solutions w C i j (n y) (τ y) (shifted (q y) i j (n y) (τ y))).2))
  rw [hx]

end ChargeLimit.FiniteScreen
