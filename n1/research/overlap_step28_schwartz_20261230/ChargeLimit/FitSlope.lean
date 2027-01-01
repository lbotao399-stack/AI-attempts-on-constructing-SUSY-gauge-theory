import ChargeLimit.FitClassical

/-! A fixed parameter interval on which the exact classical rate multiplier is bounded away from zero. -/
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

lemma classical_half (hM : 0 < M) (ht : |t| * (N.val:ℝ)^2 ≤ Real.sqrt (1/(2*M)))
    (hx : |classicalRatio i j N t - 1| ≤ M * (|t| * N.val)^2) :
    1/2 ≤ classicalRatio i j N t := by
  have hn : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  have hs : |t| * N.val ≤ Real.sqrt (1/(2*M)) :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide : (2:ℕ) ≠ 0)) (abs_nonneg t)).trans ht
  have he := pow_le_pow_left₀ (by positivity) hs 2
  rw [Real.sq_sqrt (by positivity)] at he
  have hh := hx.trans (mul_le_mul_of_nonneg_left he hM.le)
  rw [show M * (1/(2*M)) = 1/2 by field_simp] at hh
  linarith only [(abs_le.mp hh).1]

theorem fixed_multiplier (L : Chart.Bounds c) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ {N : ℕ+} {t : ℝ}, 4 ≤ N.val →
    |t| * (N.val:ℝ)^2 ≤ δ → ∀ i j, i ≠ j →
      1/2 ≤ classicalRatio i j N t ∧
      |classicalRatio i j N t - 1| ≤ M * (|t| * N.val)^2 := by
  obtain ⟨δ,M,hd,hM,h⟩ := classical_ratio L
  refine ⟨min δ (Real.sqrt (1/(2*M))),M,lt_min hd (by positivity),hM,?_⟩
  intro N t n₀ ht i j e
  have he := h n₀ (ht.trans (min_le_left _ _)) i j e
  exact ⟨classical_half hM (ht.trans (min_le_right _ _)) he,he⟩

end ChargeLimit.BoxLaw
