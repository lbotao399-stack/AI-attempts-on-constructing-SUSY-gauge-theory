import ChargeLimit.FiniteDelta

/-! A logarithmic inverse-coupling band and a nonzero amplitude interval with the same signed logarithm. -/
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

def FiniteReadings (c : SU2 → ℝ) (C δ B K : ℝ) :=
  ∀ {N : ℕ+} {β t : ℝ}, 4 ≤ N.val → C * Real.log N.val ≤ β → |t| * (N.val:ℝ)^2 ≤ δ →
    1 ≤ β ∧ ∀ i j, i ≠ j →
      Live β c i j N t ∧
      |measuredGauge β c i j N t| ≤ B + K * (|t| * (N.val:ℝ)^3)^2 ∧
      |measuredSigned β c i j N t - 2/(3*Real.pi^2) * Real.log N.val| ≤
        B + K * (|t| * (N.val:ℝ)^3)^2

theorem Setup.finite_readings (T : Setup c) :
    ∃ C δ B K : ℝ, 0 < C ∧ 0 < δ ∧ 0 < B ∧ 0 < K ∧ FiniteReadings c C δ B K := by
  obtain ⟨C,δ,K,hC,hδ,hK,h⟩ := T.increments
  obtain ⟨D,B,hD,hB,hg⟩ := T.readings
  refine ⟨max C D,δ,B,K,lt_max_of_lt_left hC,hδ,hB,hK,?_⟩
  intro N β t n₀ hb ht
  have he : Band (max C D) N β := ⟨by omega,hb⟩
  obtain ⟨hp,hh⟩ := h n₀ (he.mono (le_max_left _ _))
  refine ⟨hp,?_⟩
  intro i j e
  obtain ⟨hu,hv,_⟩ := (hg n₀ (he.mono (le_max_right _ _)).lower).2 i j e
  refine ⟨hh.live ht i j,?_,?_⟩
  · rw [add_comm]
    have hw := abs_sub_le (measuredGauge β c i j N t) (measuredGauge β c i j N 0) 0
    rw [sub_zero,sub_zero] at hw
    exact hw.trans (add_le_add (hh.gauge ht i j) hu)
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add (hh.signed ht i j) hv)

theorem finite_logarithm :
    ∃ c : SU2 → ℝ, IsCutoff c ∧
    ∃ C δ B K : ℝ, 0 < C ∧ 0 < δ ∧ 0 < B ∧ 0 < K ∧ FiniteReadings c C δ B K := by
  obtain ⟨c,hc,⟨T⟩⟩ := setup
  exact ⟨c,hc,T.finite_readings⟩

end ChargeLimit.BoxLaw
