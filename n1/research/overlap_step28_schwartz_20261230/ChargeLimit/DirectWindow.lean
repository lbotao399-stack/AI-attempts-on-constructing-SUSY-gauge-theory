import ChargeLimit.DirectScale
import ChargeLimit.DirectRestore

/-! One cutoff for all volumes, both channels, all twelve ordered axes and the whole nonzero amplitude interval. -/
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

def DirectWindow (c : SU2 → ℝ) (C δ B K M : ℝ) :=
  ∀ {N : ℕ+} {β t : ℝ}, 4 ≤ N.val → C * Real.log N.val ≤ β → |t| * (N.val:ℝ)^2 ≤ δ →
    1 ≤ β ∧ ∀ i j, i ≠ j → Live β c i j N t ∧
      ∀ p : Channel,
        |β * (p.secant β c i j N t / schurCost i j N - 1) - p.slope * Real.log N.val| ≤
          B + K * (|t| * (N.val:ℝ)^3)^2 + β * M * (|t| * N.val)^2

theorem Setup.direct (T : Setup c) :
    ∃ C δ B K M : ℝ, 0 < C ∧ 0 < δ ∧ 0 < B ∧ 0 < K ∧ 0 < M ∧ DirectWindow c C δ B K M := by
  obtain ⟨C,δ,B,K,hC,hd,hB,hK,h⟩ := T.finite_readings
  obtain ⟨a,M,ha,hM,hg⟩ := classical_pair T.L
  let E := AxialSchur.errorScale
  have hp : 0 < E := AxialSchur.scale_pos
  have hu := AxialSchur.slope_pos
  refine ⟨C,min δ a,B+(B+AxialSchur.slope)*E,K*(1+E),M*(1+E),hC,lt_min hd ha,
    by positivity,by positivity,by positivity,?_⟩
  intro N β t n₀ hb ht
  obtain ⟨he,hf⟩ := le_min_iff.mp ht
  obtain ⟨hβ,hs⟩ := h n₀ hb he
  refine ⟨hβ,?_⟩
  intro i j e
  refine ⟨(hs i j e).1,?_⟩
  intro p
  rw [p.relative n₀ e]
  refine (p.convert n₀ e (p.restored h n₀ hb he e (hg n₀ hf i j))).trans_eq ?_
  unfold E
  ring

theorem direct_logarithm : ∃ c : SU2 → ℝ, IsCutoff c ∧
    ∃ C δ B K M : ℝ, 0 < C ∧ 0 < δ ∧ 0 < B ∧ 0 < K ∧ 0 < M ∧ DirectWindow c C δ B K M := by
  obtain ⟨c,hc,⟨T⟩⟩ := setup
  exact ⟨c,hc,T.direct⟩

end ChargeLimit.BoxLaw
