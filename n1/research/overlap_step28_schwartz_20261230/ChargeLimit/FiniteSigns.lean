import ChargeLimit.FiniteDirection

/-! One finite-amplitude range with positive signed and gauge densities, both phases, all transverse directions. -/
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

def Live (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) :=
  ∀ s, let V := Tree.lift (mode i j s N) t
    0 < TreeHaar.density β c V ∧ 0 < Thermal.Signed.density β c V

lemma live_and_error (hc : IsCutoff c) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ {N : ℕ+} {β t : ℝ}, 4 ≤ N.val → 0 < β →
    |t| * (N.val:ℝ)^2 ≤ δ → ∀ i j,
      Live β c i j N t ∧
      |HardStep.experiment β c i j N t - HardStep.experiment β c i j N 0| ≤
        K * (|t| * (N.val:ℝ)^3)^2 := by
  obtain ⟨a,D,ha,_,h⟩ := HardStep.error hc
  obtain ⟨b,K,hb,hK,hg⟩ := HardStep.measured_error hc
  refine ⟨min a b / 2,K,half_pos (lt_min ha hb),hK,?_⟩
  intro N β t n₀ hp ht i j
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (ht.trans_lt (half_lt_self (lt_min ha hb)))
  refine ⟨?_,?_⟩
  · intro s
    have hx := (mul_le_mul_of_nonneg_left (HardStep.size i j s N) (abs_nonneg t)).trans_lt h₁
    obtain ⟨hu,hv,_⟩ := h hp i (shape (opposite N) j s) t hx
    exact ⟨hu,hv⟩
  rw [HardStep.regular]
  exact hg hp n₀ i j t h₂

lemma signed_increment (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) :
    measuredSigned β c i j N t - measuredSigned β c i j N 0 =
      (measuredGauge β c i j N t - measuredGauge β c i j N 0) +
      (HardStep.experiment β c i j N t - HardStep.experiment β c i j N 0) := by
  rw [← HardStep.difference,← HardStep.difference]
  ring

end ChargeLimit.BoxLaw
