import ChargeLimit.SpatialPhase
import ChargeLimit.ScalarAxis

/-! A single positive heat slice, observed at every spatial
displacement, distinguishes all finite momentum vectors. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

open Tubes

lemma pair_sum (p : Fin 4 → ℝ) (a : Three) :
    spacePair p a = ∑ i : Fin 3, -p i.castSucc * a i := by
  rw [pair_inner,PiLp.inner_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change -⟪a i,p i.castSucc⟫_ℝ = _
  simp

def spatialAxis (i : Fin 3) : Three := EuclideanSpace.single i 1

lemma pair_axis (p : Fin 4 → ℝ) (i : Fin 3) : spacePair p (spatialAxis i) = -p i.castSucc := by
  rw [pair_sum]
  simp [spatialAxis]

lemma phase_injective {q : Fin 4 → ℝ} (h : ∀ a, spatialPhase p 1 a = spatialPhase q 1 a) :
    p = q := by
  have ht := h 0
  rw [spatialPhase_zero,spatialPhase_zero,ofReal_inj,Real.exp_eq_exp,one_mul,one_mul,
    neg_inj] at ht
  have he (a : Three) : spacePair p a = spacePair q a := by
    apply ScalarStep.scalar_unique
    intro r
    have hu := h (r • a)
    rw [spatialPhase,spatialPhase,ht,pair_scale,pair_scale,mul_comm r,mul_comm r,
      ofReal_mul,ofReal_mul,← mul_assoc I,← mul_assoc I] at hu
    exact mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hu
  funext i
  cases i using Fin.lastCases with
  | last => exact ht
  | cast i => simpa only [pair_axis,neg_inj] using he (spatialAxis i)

lemma cone_of_speed (ht : 0 ≤ p 3) (h : ∀ a, |spacePair p a| ≤ ‖a‖ * p 3) :
    cone p := by
  let v : X := WithLp.toLp 2 p
  have he := h (spacePart v)
  rw [pair_inner,abs_neg] at he
  change |⟪spacePart v,spacePart v⟫_ℝ| ≤ ‖spacePart v‖ * p 3 at he
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at he
  change weakFuture v
  apply weak_iff.mpr
  rcases (norm_nonneg (spacePart v)).eq_or_lt with hp|hp
  · rw [← hp]
    exact ht
  exact le_of_mul_le_mul_left he hp

end ChargeLimit.Heat
