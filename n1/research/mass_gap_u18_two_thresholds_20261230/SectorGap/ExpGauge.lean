import SectorGap.ExpList
import LatticeDag.PeriodicAlgebra
import PhysicalSector.Positive

/-!
# The finite-moment comparison on the original magnetic cover

The reference density retains the collar and the signed massless
Berezin functional. Only the gauge parameter of the reference is
set to zero. The observable is always held fixed.
-/

noncomputable section
open MeasureTheory LatticeGap LatticeGap.Xi LatticeDag
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open XuGap.ActualU1GaugeAdmissionU01

namespace SectorGap.Gauge

variable {n : ℕ} [NeZero n]

def loopTrace (U : Config n) (x : Site n) (μ ν : Fin 4) : ℝ :=
  traceReal (plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν) / 2

theorem trace_bound (U : Config n) (x : Site n) (μ ν : Fin 4) :
    |loopTrace U x μ ν| ≤ 1 := by
  rw [loopTrace,← plaquette_group_matrix]
  generalize plaquetteGroup (Magnetic.lift U) (Magnetic.embed x) μ ν = u
  have e (i : Fin 2) : |(fundamental u i i).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (XuGap.ActualSU2HaarU01.unitary_entry_norm u.val i i)
  unfold traceReal Matrix.trace
  simp only [Fin.sum_univ_two,Complex.add_re]
  change |((fundamental u 0 0).re+(fundamental u 1 1).re)/2| ≤ 1
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (e 0),abs_le.mp (e 1)]

def action (U : Config n) : ℝ :=
  ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then loopTrace U x μ ν else 0

theorem action_cont : Continuous (action (n := n)) := by
  unfold action
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun μ _ =>
    continuous_finset_sum _ fun ν _ => ?_
  by_cases h : μ < ν
  · simp only [if_pos h]
    exact (traceReal_continuous.comp
      ((plaquette_continuous (Magnetic.embed x) μ ν).comp Periodic.lift_continuous)).div_const _
  · simp only [if_neg h]
    exact continuous_const

theorem planes (b : ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then b else 0) = b * 6 := by
  have six : (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (1:ℕ) else 0) = 6 := by decide
  have real : (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (1:ℝ) else 0) = 6 := by
    exact_mod_cast six
  rw [← real]
  simp only [Finset.mul_sum,mul_ite,mul_one,mul_zero]

theorem action_bound (U : Config n) : |action U| ≤ 6 * (n:ℝ)^4 := by
  have aux {I : Type} [Fintype I] (f g : I → ℝ) (h : ∀ i, |f i| ≤ g i) :
      |∑ i, f i| ≤ ∑ i, g i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => h i))
  calc
    _ ≤ ∑ _x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (1:ℝ) else 0 := by
      unfold action
      refine aux _ _ fun x => aux _ _ fun μ => aux _ _ fun ν => ?_
      split
      · exact trace_bound U x μ ν
      · exact abs_zero.le
    _ = _ := by
      simp only [planes]
      norm_num [Site]
      <;> ring

/-- Factorization before integration. -/
theorem split (β : ℝ) (U : Config n) :
    Magnetic.gaugeDensity β U = Real.exp (β * action U) * Magnetic.gaugeDensity 0 U := by
  simp only [Magnetic.gaugeDensity,action,Finset.mul_sum,Real.exp_sum]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun μ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  split_ifs
  · simp [plaquetteWeight,loopTrace,div_mul_eq_mul_div,mul_div_assoc]
  · simp

def tilt (n : ℕ) [NeZero n] (β : ℝ) : ExpCut.Tilt (Config n) :=
  ⟨action,6 * (n:ℝ)^4,β,action_cont,action_bound⟩

def base (O : Config n → Obs n) (U : Config n) : ℝ :=
  ((Magnetic.gaugeDensity 0 U : ℂ) * Magnetic.berezin U 0 (O U)).re

theorem base_integrable {O : Config n → Obs n} (ok : O ∈ Compact.Good n) :
    Integrable (base O) (linkMeasure n) :=
  Complex.reCLM.integrable_comp (Periodic.good_integrable 0 0 ok)

theorem reference {O : Config n → Obs n} (ok : O ∈ Compact.Good n) (β : ℝ) :
    (tilt n β).actual (linkMeasure n) (base O) = (Magnetic.integral β 0 O).re := by
  change _ = Complex.reCLM (∫ U, (Magnetic.gaugeDensity β U : ℂ) *
    Magnetic.berezin U 0 (O U) ∂linkMeasure n)
  rw [← Complex.reCLM.integral_comp_comm (Periodic.good_integrable β 0 ok)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change Real.exp (β * action U) * base O U =
    ((Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U 0 (O U)).re
  rw [split β,Complex.ofReal_mul,mul_assoc,Complex.re_ofReal_mul]
  rfl

def neutral (n : ℕ) [NeZero n] := base (fun _ : Config n => (1 : Obs n))

theorem neutral_pos (g : Geometry) (U : Config g.n) :
    0 ≤ neutral g.n U := (PhysicalSector.magnetic_density g 0 U).1

theorem neutral_integrable (n : ℕ) [NeZero n] : Integrable (neutral n) (linkMeasure n) :=
  base_integrable (Compact.good_const 1)

theorem normalizer (n : ℕ) [NeZero n] (β : ℝ) :
    (tilt n β).actual (linkMeasure n) (neutral n) = (Magnetic.vacuum n β 0).re :=
  reference (Compact.good_const 1) β

/-- At relative tolerance one this is solely a finite sum of
unmarked action moments of order below ceil(24 |β| n^4)+1. -/
def polynomial (n : ℕ) [NeZero n] (β : ℝ) :=
  (tilt n β).series (linkMeasure n) (neutral n) 1

theorem polynomial_bounds (g : Geometry) (β : ℝ) :
    polynomial g.n β ≤ (Magnetic.vacuum g.n β 0).re ∧
      (Magnetic.vacuum g.n β 0).re ≤ 2 * polynomial g.n β := by
  have h := (tilt g.n β).sandwich (neutral_integrable g.n) (neutral_pos g) zero_lt_one
  rw [normalizer,one_add_one_eq_two,← (tilt g.n β).series_eq (neutral_integrable g.n)] at h
  exact h

/-- Explicit subtraction determined before either limit. -/
def subtraction (n : ℕ) [NeZero n] (β : ℝ) := Real.log (polynomial n β)

theorem compensation (g : Geometry) (β : ℝ) :
    1 ≤ Real.exp (-subtraction g.n β) * (Magnetic.vacuum g.n β 0).re ∧
    Real.exp (-subtraction g.n β) * (Magnetic.vacuum g.n β 0).re ≤ 2 := by
  obtain ⟨lo,hi⟩ := polynomial_bounds g β
  have pos : 0 < polynomial g.n β := pos_of_mul_pos_right
    ((PhysicalSector.magnetic_positive g β).trans_le hi) (by norm_num)
  rw [subtraction,Real.exp_neg,Real.exp_log pos,inv_mul_eq_div]
  exact ⟨(le_div_iff₀ pos).mpr (by rw [one_mul]; exact lo),(div_le_iff₀ pos).mpr hi⟩

end SectorGap.Gauge

#print axioms SectorGap.Gauge.trace_bound
#print axioms SectorGap.Gauge.action_cont
#print axioms SectorGap.Gauge.planes
#print axioms SectorGap.Gauge.action_bound
#print axioms SectorGap.Gauge.split
#print axioms SectorGap.Gauge.base_integrable
#print axioms SectorGap.Gauge.reference
#print axioms SectorGap.Gauge.neutral_pos
#print axioms SectorGap.Gauge.neutral_integrable
#print axioms SectorGap.Gauge.normalizer
#print axioms SectorGap.Gauge.polynomial_bounds
#print axioms SectorGap.Gauge.compensation
