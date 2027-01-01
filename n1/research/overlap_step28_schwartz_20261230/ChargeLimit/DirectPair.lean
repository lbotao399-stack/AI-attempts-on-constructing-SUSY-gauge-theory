import ChargeLimit.DirectClassical

/-! After normalization by the free Wilson wave energy the classical remainder is bounded by a constant times t squared N squared. -/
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

theorem classical_pair (L : Chart.Bounds c) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ {N : ℕ+} {t : ℝ}, 4 ≤ N.val →
    |t| * (N.val:ℝ)^2 ≤ δ → ∀ i j,
      |(classicalPair i j N t - schurCost i j N) / wilsonCost N| ≤
        M * (|t| * N.val)^2 := by
  obtain ⟨δ,M,hd,hM,h⟩ := classical_ray L
  refine ⟨δ,M/4,hd,by positivity,?_⟩
  intro N t n₀ ht i j
  by_cases h₀ : t = 0
  · simp [h₀,classicalPair]
  have hs := sum_classical (h (small_mode i j false N) ht) (h (small_mode i j true N) ht) h₀
  rw [HardStep.sum_sq] at hs
  have hp := Screening.cost_pos (N:=N) (by omega)
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,classicalPair,if_neg h₀,schurCost]
  refine hs.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (HardStep.cost_lower n₀)
    (by positivity : 0 ≤ M/4 * (|t| * N.val)^2))
  rw [mul_pow (|t|),sq_abs]
  exact le_of_eq (by ring)

end ChargeLimit.BoxLaw
