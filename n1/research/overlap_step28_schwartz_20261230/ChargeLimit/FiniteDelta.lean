import ChargeLimit.FiniteSigns

/-! Uniform increments of both physical readings from their actual finite-temperature coefficients. -/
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

structure Increments (β : ℝ) (c : SU2 → ℝ) (N : ℕ+) (δ K : ℝ) : Prop where
  live : ∀ {t : ℝ}, |t| * (N.val:ℝ)^2 ≤ δ → ∀ i j, Live β c i j N t
  gauge : ∀ {t : ℝ}, |t| * (N.val:ℝ)^2 ≤ δ → ∀ i j,
    |measuredGauge β c i j N t - measuredGauge β c i j N 0| ≤ K * (|t| * (N.val:ℝ)^3)^2
  signed : ∀ {t : ℝ}, |t| * (N.val:ℝ)^2 ≤ δ → ∀ i j,
    |measuredSigned β c i j N t - measuredSigned β c i j N 0| ≤ K * (|t| * (N.val:ℝ)^3)^2

theorem Setup.increments (T : Setup c) :
    ∃ C δ K : ℝ, 0 < C ∧ 0 < δ ∧ 0 < K ∧
    ∀ {N : ℕ+} {β : ℝ}, 4 ≤ N.val → Band C N β → 1 ≤ β ∧ Increments β c N δ K := by
  obtain ⟨C,δ,B,hC,hδ,hB,h⟩ := T.slope
  obtain ⟨a,K,ha,hK,hg⟩ := live_and_error T.profile.valid
  refine ⟨C,min δ a,2*B+K,hC,lt_min hδ ha,by positivity,?_⟩
  intro N β n₀ hb
  obtain ⟨hp,he⟩ := h hb
  refine ⟨hp,?_,?_,?_⟩
  · intro t ht i j
    exact (hg n₀ (zero_lt_one.trans_le hp) (ht.trans (min_le_right _ _)) i j).1
  · intro t ht i j
    exact (he.paired hB n₀ (ht.trans (min_le_left _ _)) i j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK.le) (sq_nonneg _))
  intro t ht i j
  rw [signed_increment,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (he.paired hB n₀ (ht.trans (min_le_left _ _)) i j)
    (hg n₀ (zero_lt_one.trans_le hp) (ht.trans (min_le_right _ _)) i j).2)

end ChargeLimit.BoxLaw
