import ChargeLimit.FSShift

/-! Simultaneous exact fits to a gauge target and a signed target with a prescribed two-term asymptotic expansion. -/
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

lemma target_slope (hn : Tendsto (fun y => (n y).val) l atTop)
    (hq : Tendsto (fun y => q y - Q * Real.log (n y).val) l (𝓝 R)) :
    Tendsto (fun y => q y / Real.log (n y).val) l (𝓝 Q) := by
  have hu := (hq.div_atTop (log_period hn)).add (tendsto_const_nhds (x:=Q))
  rw [zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [(log_period hn).eventually (eventually_gt_atTop 0)] with y hy
  field_simp
  ring

def shifted (q : ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) := q + matterShift i j N t

theorem joint (h : Calibration w C δ B K M) (hd : 0 < δ) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop) (hz : ∀ᶠ y in l, τ y ≠ 0)
    (ht : Tendsto (fun y => |τ y| * ((n y).val:ℝ)^3) l (𝓝 0))
    (hq : Tendsto (fun y => q y - Q * Real.log (n y).val) l (𝓝 R)) (hQ : C < Q) :
    (∀ᶠ y in l, let v := shifted (q y) i j (n y) (τ y)
      signed.solutions w C i j (n y) (τ y) v = gauge.solutions w C i j (n y) (τ y) (q y) ∧
      IsLeast (signed.solutions w C i j (n y) (τ y) v)
        (gauge.fitted w C i j (n y) (τ y) (q y))) ∧
    Tendsto (fun y => gauge.fitted w C i j (n y) (τ y) (q y) / Real.log (n y).val)
      l (𝓝 Q) ∧
    Tendsto (fun y => shifted (q y) i j (n y) (τ y) -
      (Q + 2/(3*Real.pi^2))*Real.log (n y).val) l (𝓝 (R + finitePart i j)) := by
  have ha := amplitude_bounded hn (ht.eventually (ge_mem_nhds zero_lt_one))
  obtain ⟨hf,hg,_⟩ := h.fit_limit hd e hn ha hz gauge (target_slope hn hq)
    (by simpa [BoxLaw.Channel.slope] using hQ)
  simp only [BoxLaw.Channel.slope,sub_zero] at hg
  refine ⟨?_,hg,(hq.add (translation e hn hz ht)).congr (fun y => by unfold shifted; ring)⟩
  filter_upwards [hn.eventually (eventually_ge_atTop 4),amplitude_interval hd hn ha,hz,hf]
    with y n₀ hy hz hy'
  have he := ((h.shift n₀ hy hz e).2.2 (shifted (q y) i j (n y) (τ y))).1
  rw [show shifted (q y) i j (n y) (τ y) - matterShift i j (n y) (τ y) = q y from
    add_sub_cancel_right _ _] at he
  exact ⟨he,he.symm ▸ hy'⟩

end ChargeLimit.FiniteScreen
