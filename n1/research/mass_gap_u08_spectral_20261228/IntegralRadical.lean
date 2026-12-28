import XuGap.IntegratedPairs
import Mathlib.Algebra.QuadraticDiscriminant

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# First moments of nonnegative products on one law

The quadratic argument includes zero integrals on either side.
-/

open MeasureTheory

variable {T : Type} [MeasurableSpace T] {μ : Measure T} {A B : T → ℝ}

theorem integral_geometric (a : ∀ t, 0 ≤ A t) (b : ∀ t, 0 ≤ B t)
    (ha : Integrable A μ) (hb : Integrable B μ)
    (hg : Integrable (fun t => Real.sqrt (A t * B t)) μ) :
    (∫ t, Real.sqrt (A t * B t) ∂μ) ≤ Real.sqrt ((∫ t, A t ∂μ) * (∫ t, B t ∂μ)) := by
  let F := fun t => Real.sqrt (A t * B t)
  have h : ∀ x : ℝ, 0 ≤ (∫ t, A t ∂μ) * (x*x) + (-2 * ∫ t, F t ∂μ) * x + (∫ t, B t ∂μ) := by
    intro x
    have p : 0 ≤ ∫ t, A t * (x*x) + (-2 * F t) * x + B t ∂μ := by
      apply integral_nonneg
      intro t
      change 0 ≤ A t * (x*x) + (-2 * F t) * x + B t
      have d : F t = Real.sqrt (A t) * Real.sqrt (B t) := Real.sqrt_mul (a t) _
      rw [d]
      have q := sq_nonneg (Real.sqrt (A t) * x - Real.sqrt (B t))
      rw [sub_sq,mul_pow,Real.sq_sqrt (a t),Real.sq_sqrt (b t)] at q
      linarith
    have hf : Integrable F μ := hg
    have u := ha.mul_const (x*x)
    have v := (hf.const_mul (-2)).mul_const x
    have uv : Integrable (fun t => A t * (x*x) + (-2 * F t) * x) μ := u.add v
    rwa [integral_add uv hb,integral_add u v,integral_mul_const,integral_mul_const,
      integral_const_mul] at p
  have d := discrim_le_zero h
  rw [discrim] at d
  change (∫ t, F t ∂μ) ≤ _
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (mul_nonneg (integral_nonneg a) (integral_nonneg b))]
  linarith

theorem geometric_domination {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    Real.sqrt (x*y) ≤ x+y := by
  apply le_of_sq_le_sq _ (add_nonneg a b)
  rw [Real.sq_sqrt (mul_nonneg a b)]
  nlinarith [sq_nonneg x,sq_nonneg y,mul_nonneg a b]

theorem geometric_integrable (a : ∀ t, 0 ≤ A t) (b : ∀ t, 0 ≤ B t)
    (ha : Integrable A μ) (hb : Integrable B μ) :
    Integrable (fun t => Real.sqrt (A t * B t)) μ := by
  refine (ha.add hb).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
    (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)) (ae_of_all _ ?_)
  intro t
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact geometric_domination (a t) (b t)

#print axioms XuGap.OriginalMeasure.Occupied.integral_geometric
#print axioms XuGap.OriginalMeasure.Occupied.geometric_domination
#print axioms XuGap.OriginalMeasure.Occupied.geometric_integrable

end XuGap.OriginalMeasure.Occupied
