import PairObserver.Moments
import Mathlib.Algebra.QuadraticDiscriminant

/-! A signed mark on each history and occupied subset. Squaring its cost handles arbitrary events. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Finset Filter
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {L μ : Type} [Fintype L] [DecidableEq L] [Fintype μ]
  {p v : Ω → Finset L → ℝ} {w : Ω → Finset L → μ → ℝ}
  {u V s a z m : ℝ}

variable {χ : Ω → Finset L → ℝ}

def sumMix (b : Bool) (p χ v : Finset L → ℝ) :=
  ∑ I ∈ classOfSize L b, p I * χ I * v I

theorem quadratic (b : Bool) (p χ v : Finset L → ℝ) (h : ∀ I, 0 ≤ p I) (x : ℝ) :
    0 ≤ sumSq b p χ * (x*x) + (2 * sumMix b p χ v) * x + sumSq b p v := by
  unfold sumSq sumMix
  rw [sum_mul,mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_nonneg fun i _ => ?_
  convert mul_nonneg (h i) (sq_nonneg (x*χ i + v i)) using 1
  ring

theorem integral_mixed {A B C : Ω → ℝ}
    (ha : Integrable A ν) (hb : AEStronglyMeasurable B ν) (hc : Integrable C ν)
    (q : ∀ᵐ ω ∂ν, ∀ x : ℝ, 0 ≤ A ω * (x*x) + (2 * B ω)*x + C ω) :
    Integrable B ν ∧ (∫ ω, B ω ∂ν)^2 ≤ (∫ ω, A ω ∂ν) * (∫ ω, C ω ∂ν) := by
  have j : Integrable B ν := by
    refine (ha.add hc).mono' hb ?_
    filter_upwards [q] with ω t
    rw [Real.norm_eq_abs,Pi.add_apply]
    exact abs_le.mpr ⟨by linarith [t 1,t (-1)], by linarith [t 1,t (-1)]⟩
  refine ⟨j,?_⟩
  have d : discrim (∫ ω, A ω ∂ν) (2 * ∫ ω, B ω ∂ν) (∫ ω, C ω ∂ν) ≤ 0 := by
    apply discrim_le_zero
    intro x
    have r := integral_nonneg_of_ae (q.mono fun _ t => t x)
    have e := (ha.mul_const (x*x)).add ((j.const_mul 2).mul_const x)
    change Integrable (fun ω => A ω * (x*x) + 2*B ω*x) ν at e
    rw [integral_add e hc, integral_add (ha.mul_const _) ((j.const_mul 2).mul_const x),
      integral_mul_const,integral_mul_const,integral_const_mul] at r
    exact r
  unfold discrim at d
  linarith

theorem marked_estimate (b : Bool)
    (hp : ∀ᵐ ω ∂ν, ∀ I, 0 ≤ p ω I)
    (ha : Integrable (fun ω => sumSq b (p ω) (χ ω)) ν)
    (hb : AEStronglyMeasurable (fun ω => sumMix b (p ω) (χ ω) (v ω)) ν)
    (hc : Integrable (fun ω => sumSq b (p ω) (v ω)) ν) :
    Integrable (fun ω => sumMix b (p ω) (χ ω) (v ω)) ν ∧
    (∫ ω, sumMix b (p ω) (χ ω) (v ω) ∂ν)^2 ≤
      (∫ ω, sumSq b (p ω) (χ ω) ∂ν) * (∫ ω, sumSq b (p ω) (v ω) ∂ν) :=
  integral_mixed ha hb hc (hp.mono fun _ t => quadratic _ _ _ _ t)

#print axioms PairObserver.sumMix
#print axioms PairObserver.quadratic
#print axioms PairObserver.integral_mixed
#print axioms PairObserver.marked_estimate

end PairObserver
end
