import ChargeLimit.TonePhase

/-! Resolving a single-direction mode into the actual coefficient matrix. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.GaugeWave

open LocalResponse (Coarse steps cross spike kernel)
open Screening (probe shape tone mesh mesh_pos phaseOf rootOf)
open Fluctuation (gaugeForm)
variable {N : ℕ+} {i j : Fin 4} {x y cut : Lattice N} {c : SU2 → ℝ} {n : ℕ}

lemma expand (i : Fin 4) (f : Screening.Sites N) :
    probe i f = ∑ x, (f x) • spike (strand N i x) := by
  funext a b y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single y]
  · change (if a = 2 ∧ b = i then f y else 0) =
      f y * (if ((y,i),2) = ((y,b),a) then (1:ℝ) else 0)
    by_cases ha : a = 2
    · subst a
      simp [eq_comm]
    simp [ha,Ne.symm ha]
  · intro x _ h
    have he : strand N i x ≠ ((y,b),a) := fun e => h (Prod.mk.inj (Prod.mk.inj e).1).1
    rw [spike,if_neg he,mul_zero]
  · simp

lemma quadratic (c : SU2 → ℝ) (i : Fin 4) (f g : Screening.Sites N) :
    gaugeForm c N (probe i f) (probe i g) =
      ∑ x, ∑ y, f x * g y * kernel c (strand N i x) (strand N i y) := by
  rw [expand,expand,map_sum]
  simp only [sum_apply,map_smul,map_sum,smul_apply,
    smul_eq_mul,Finset.mul_sum,LocalResponse.kernel,mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

end ChargeLimit.GaugeWave
