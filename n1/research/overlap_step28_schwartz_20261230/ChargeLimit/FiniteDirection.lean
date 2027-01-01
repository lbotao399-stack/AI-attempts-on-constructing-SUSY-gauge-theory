import ChargeLimit.TraceSlope
import ChargeLimit.HarvestLimit

/-! The two phases have exactly the amplitude and mass required by the fixed-color slope estimate. -/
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

lemma shape_unit (cut : Lattice N) (j : Fin 4) (s : Bool) (x : Lattice N) :
    |shape cut j s x| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow,← Screening.squares cut j x]
  cases s
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma mode_unit (i j : Fin 4) (s : Bool) (N : ℕ+) : ‖mode i j s N‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
  rw [Real.norm_eq_abs,mode,probe]
  split
  · exact shape_unit _ _ _ _
  simp

lemma small_mode (i j : Fin 4) (s : Bool) (N : ℕ+) : SmallProbe (mode i j s N) :=
  ⟨polarized_probe _ _,mode_unit _ _ _ _,(HardStep.mass_bound i j s N).trans_eq (area_sq N).symm⟩

lemma Slope.paired (h : Slope r β c N δ B) (hp : 0 < B) (n₀ : 4 ≤ N.val)
    (ht : |t| * (N.val:ℝ)^2 ≤ δ) (i j : Fin 4) :
    |measuredGauge β c i j N t - measuredGauge β c i j N 0| ≤
      2 * B * (|t| * (N.val:ℝ)^3)^2 := by
  rw [mul_assoc]
  refine HardStep.paired_bound n₀ (by positivity) fun s => ?_
  refine (h.estimate (small_mode i j s N) ht).trans_eq ?_
  rw [area,mul_pow (|t|),sq_abs]
  ring

end ChargeLimit.BoxLaw
