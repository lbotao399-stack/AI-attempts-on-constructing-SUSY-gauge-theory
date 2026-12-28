import XuGap.ActualU1FiniteWellDefined
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Positivity and full support for the actual compact link prior
-/

open MeasureTheory XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeContinuityU01

theorem gauge_full : Measure.IsOpenPosMeasure gaugeHaar := by
  unfold gaugeHaar XuGap.ActualSU2HaarU01.haar
  infer_instance

theorem links_full (n : ℕ) : Measure.IsOpenPosMeasure (linkMeasure n) := by
  letI := gauge_full
  unfold linkMeasure
  infer_instance

theorem links_probability (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

theorem bump_nonneg (A : Mat2) : 0 ≤ cutoffBump A := by
  unfold cutoffBump
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem bump_at_one : 0 < cutoffBump 1 := by
  have t : traceReal 1 = 2 := by norm_num [traceReal,Matrix.trace_one]
  rw [cutoffBump,t,if_pos (by norm_num)]
  exact Real.exp_pos _

theorem collar_nonneg (A : Mat2) : 0 ≤ collar A :=
  integral_nonneg (fun _ => mul_nonneg (bump_nonneg _) (bump_nonneg _))

theorem collar_at_one : 0 < collar 1 := by
  letI := gauge_full
  simp only [collar,star_one,one_mul]
  have c := cutoffBump_continuous.comp fundamental_continuous
  apply (c.mul c).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => mul_nonneg (bump_nonneg _) (bump_nonneg _))
    (x := (1:SU2))
  simp only [Function.comp_apply,fund_one]
  exact (mul_pos bump_at_one bump_at_one).ne'

theorem plaquette_nonneg (β : ℝ) (A : Mat2) : 0 ≤ plaquetteWeight β A :=
  mul_nonneg (Real.exp_pos _).le (collar_nonneg _)

theorem density_nonneg {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) : 0 ≤ gaugeDensity β U := by
  refine prod_nonneg (fun _ _ => prod_nonneg (fun _ _ => prod_nonneg (fun _ _ => ?_)))
  split
  · exact plaquette_nonneg _ _
  · exact zero_le_one

theorem density_at_one (n : ℕ) [NeZero n] (β : ℝ) :
    0 < gaugeDensity β (1:Config n) := by
  refine prod_pos (fun _ _ => prod_pos (fun _ _ => prod_pos (fun _ _ => ?_)))
  split
  · simp only [plaquette,Pi.one_apply,fund_one,star_one,one_mul,plaquetteWeight]
    exact mul_pos (Real.exp_pos _) collar_at_one
  · exact zero_lt_one

#print axioms XuGap.OriginalMeasure.gauge_full
#print axioms XuGap.OriginalMeasure.links_full
#print axioms XuGap.OriginalMeasure.links_probability
#print axioms XuGap.OriginalMeasure.bump_nonneg
#print axioms XuGap.OriginalMeasure.bump_at_one
#print axioms XuGap.OriginalMeasure.collar_nonneg
#print axioms XuGap.OriginalMeasure.collar_at_one
#print axioms XuGap.OriginalMeasure.plaquette_nonneg
#print axioms XuGap.OriginalMeasure.density_nonneg
#print axioms XuGap.OriginalMeasure.density_at_one

end XuGap.OriginalMeasure
