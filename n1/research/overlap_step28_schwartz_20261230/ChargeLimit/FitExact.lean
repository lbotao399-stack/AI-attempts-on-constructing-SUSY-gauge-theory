import ChargeLimit.FitWindow
import ChargeLimit.FitTarget

/-! The least bare coupling matching a prescribed paired density ratio and the interval containing every solution. -/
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

def Channel.threshold (p : Channel) (C B K : ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) :=
  C * Real.log N.val * classicalRatio i j N t + p.slope * Real.log N.val + readoutError B K N t

def Channel.fitted (p : Channel) (c : SU2 → ℝ) (C : ℝ) (i j : Fin 4) (N : ℕ+) (t q : ℝ) :=
  firstCrossing (p.observed c i j N t) (C * Real.log N.val) q

def Channel.solutions (p : Channel) (c : SU2 → ℝ) (C : ℝ) (i j : Fin 4) (N : ℕ+) (t q : ℝ) :=
  {β | C * Real.log N.val ≤ β ∧ p.ratio β c i j N t = Real.exp (-q * t^2 * schurCost i j N)}

theorem Calibration.exact_fit (h : Calibration c C δ B K M) (n₀ : 4 ≤ N.val)
    (ht : |t| * (N.val:ℝ)^2 ≤ δ) (hz : t ≠ 0) (e : i ≠ j) (p : Channel)
    (hq : p.threshold C B K i j N t ≤ q) :
    IsLeast (p.solutions c C i j N t q) (p.fitted c C i j N t q) ∧
    StrictMonoOn (p.fitted c C i j N t) (Ici (p.threshold C B K i j N t)) ∧
    ∀ β ∈ p.solutions c C i j N t q, Live β c i j N 0 ∧ Live β c i j N t ∧
      p.observed c i j N t β = q ∧
      β ∈ Icc ((q - p.slope * Real.log N.val - readoutError B K N t) / classicalRatio i j N t)
        ((q - p.slope * Real.log N.val + readoutError B K N t) / classicalRatio i j N t) := by
  obtain ⟨_,hg,hf⟩ := h.ready n₀ ht hz i j e
  have he (β : ℝ) : β ∈ p.solutions c C i j N t q ↔
      C * Real.log N.val ≤ β ∧ p.observed c i j N t β = q := by
    apply and_congr_right
    intro hb
    obtain ⟨hp,h₀,hv⟩ := hg β hb
    exact (p.observed_iff h₀ hv (zero_lt_one.trans_le hp) hz n₀ e q).symm
  obtain ⟨hb,hm,_,hl⟩ := (hf p).spec hq
  refine ⟨⟨(he _).mpr ⟨hb,hm⟩,fun {β} hx => ?_⟩,(hf p).strict,?_⟩
  · obtain ⟨hu,hv⟩ := (he β).mp hx
    exact hl β hu hv
  intro β hx
  obtain ⟨hu,hv⟩ := (he β).mp hx
  have hh := (hg β hu).2
  exact ⟨hh.1,hh.2,hv,(hf p).bracket hu hv⟩

end ChargeLimit.BoxLaw
