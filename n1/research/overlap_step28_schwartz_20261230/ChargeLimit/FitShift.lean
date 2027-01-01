import ChargeLimit.FitLimit
import ChargeLimit.FitMatter

/-! The same microscopic coupling solves the two targets separated by the exact Pfaffian reading. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open LocalResponse (Coarse steps cross spike lift)
open Fluctuation (gradient SiteColour perturb grad_tangent rateShift)
open Screening (probe shape mesh mesh_pos cosSite sinSite wilsonCost)
open GaugeWave (strand sep corr)
variable {N : ℕ+} {β C B W t : ℝ} {c : SU2 → ℝ} {i j : Fin 4}
  {P : ℝ → GaugeField N} {A : Tree.Links N} {x y cut : Lattice N}
open HardStep (measuredGauge measuredSigned paired mode schurCost coefficient)
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ}
open Saddle.Matching (wilsonAt signedAt)
variable {r δ K D U V R a κ : ℝ}
variable {M E F : ℝ} {s : Bool}
variable {p : Channel}
variable {a₀ m d q z x : ℝ} {f : ℝ → ℝ}
variable {u : α → ℝ} {Q : ℝ}

theorem Calibration.shift (h : Calibration c C δ B K M) (n₀ : 4 ≤ N.val)
    (ht : |t| * (N.val:ℝ)^2 ≤ δ) (hz : t ≠ 0) (e : i ≠ j) :
    0 < matterRatio i j N t ∧
    |matterShift i j N t - 2/(3*Real.pi^2) * Real.log N.val| ≤ 2 * readoutError B K N t ∧
    ∀ q : ℝ,
      Channel.signed.solutions c C i j N t q =
        Channel.gauge.solutions c C i j N t (q - matterShift i j N t) ∧
      Channel.signed.fitted c C i j N t q =
        Channel.gauge.fitted c C i j N t (q - matterShift i j N t) := by
  obtain ⟨_,hg,hf⟩ := h.ready n₀ ht hz i j e
  let a := C * Real.log N.val
  obtain ⟨hb,h₀,hu⟩ := hg a le_rfl
  obtain ⟨hp,he⟩ := split_reading h₀ hu (zero_lt_one.trans_le hb) hz
  refine ⟨hp,?_,?_⟩
  · have hs := (hf .signed).estimate a le_rfl
    have hw := (hf .gauge).estimate a le_rfl
    simp only [Channel.slope,zero_mul,add_zero] at hs hw
    apply abs_le.mpr
    constructor <;> linarith only [he,(abs_le.mp hs).1,(abs_le.mp hs).2,
      (abs_le.mp hw).1,(abs_le.mp hw).2]
  intro q
  have H (β : ℝ) (hy : C * Real.log N.val ≤ β) :
      Channel.signed.observed c i j N t β = q ↔
        Channel.gauge.observed c i j N t β = q - matterShift i j N t := by
    obtain ⟨hv,h₁,h₂⟩ := hg β hy
    rw [(split_reading h₁ h₂ (zero_lt_one.trans_le hv) hz).2,eq_sub_iff_add_eq]
  constructor
  · ext β
    apply and_congr_right
    intro hy
    obtain ⟨hv,h₁,h₂⟩ := hg β hy
    have hr := zero_lt_one.trans_le hv
    rw [← Channel.signed.observed_iff h₁ h₂ hr hz n₀ e,
      ← Channel.gauge.observed_iff h₁ h₂ hr hz n₀ e]
    exact H β hy
  unfold Channel.fitted firstCrossing
  congr 1
  ext β
  exact and_congr_right (H β)

end ChargeLimit.BoxLaw
