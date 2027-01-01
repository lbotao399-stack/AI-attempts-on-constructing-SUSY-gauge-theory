import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A zero finite sum of positive heat-damped open sector Grams
detects pointwise zero throughout the open positive-momentum chart.
This is for native null G (point kernels), so no auxiliary compact
smear Fourier factor or real-time limit is needed. -/
namespace FreeZeroPointGramLite
open MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem zero_integral_open {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (U : Set X) (hU : IsOpen U)
    (A : X → ℂ) (hA : ContinuousOn A U)
    (hi : Integrable (fun p => ‖A p‖^2) μ)
    (hzero : (∫ p, ‖A p‖^2 ∂μ) = 0) : EqOn A 0 U := by
  have he : (fun p => ‖A p‖^2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => sq_nonneg ‖A p‖) hi).mp hzero
  have hz : A =ᵐ[μ] 0 := by
    filter_upwards [he] with p hp
    change ‖A p‖^2 = 0 at hp
    change A p = 0
    have hn : ‖A p‖ = 0 := by nlinarith [norm_nonneg (A p)]
    exact norm_eq_zero.mp hn
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hz) hU hA continuousOn_const

theorem sector_zero {J : Type*} [Fintype J] (I w : J → ℝ)
    (hi : ∀ j, 0 ≤ I j) (hw : ∀ j, 0 < w j) (h : ∑ j, w j * I j = 0) (j : J) :
    I j = 0 := by
  classical
  have le : w j * I j ≤ ∑ k, w k * I k :=
    Finset.single_le_sum (fun k _ => mul_nonneg (hw k).le (hi k)) (Finset.mem_univ j)
  rw [h] at le
  by_contra hz
  have hI : 0 < I j := lt_of_le_of_ne (hi j) (Ne.symm hz)
  exact (not_lt_of_ge le) (mul_pos (hw j) hI)

theorem sector_integral_open {J : Type*} [Fintype J] {X : J → Type*}
    [∀ j, TopologicalSpace (X j)] [∀ j, MeasurableSpace (X j)]
    [∀ j, OpensMeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, (μ j).IsOpenPosMeasure]
    (U : ∀ j, Set (X j)) (hU : ∀ j, IsOpen (U j))
    (A : ∀ j, X j → ℂ) (hA : ∀ j, ContinuousOn (A j) (U j))
    (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (hi : ∀ j, Integrable (fun p => ‖A j p‖^2) (μ j))
    (hzero : ∑ j, w j * (∫ p, ‖A j p‖^2 ∂μ j) = 0) :
    ∀ j, EqOn (A j) 0 (U j) := by
  intro j
  apply zero_integral_open (μ j) (U j) (hU j) (A j) (hA j) (hi j)
  exact sector_zero (fun k => ∫ p, ‖A k p‖^2 ∂μ k) w
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hw hzero j

/-- A positive exponential factor on the chart may be removed exactly;
no limit to time zero is taken. -/
theorem remove_heat {X : Type*} (U : Set X) (A B : X → ℂ) (heat : X → ℝ)
    (h : ∀ p ∈ U, A p = (Real.exp (heat p) : ℂ) * B p)
    (hz : EqOn A 0 U) : EqOn B 0 U := by
  intro p hp
  have he : (Real.exp (heat p) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have e := hz hp
  change A p = 0 at e
  rw [h p hp] at e
  exact (mul_eq_zero.mp e).resolve_left he

#print axioms FreeZeroPointGramLite.zero_integral_open
#print axioms FreeZeroPointGramLite.sector_zero
#print axioms FreeZeroPointGramLite.sector_integral_open
#print axioms FreeZeroPointGramLite.remove_heat
end
end FreeZeroPointGramLite
