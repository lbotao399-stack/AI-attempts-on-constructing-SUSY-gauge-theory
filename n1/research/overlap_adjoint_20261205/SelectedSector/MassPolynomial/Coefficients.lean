import MassPolynomial.Filter

/-! Recover successive polynomial coefficients measurably by removing the constant term and dividing by the variable away from zero. -/
namespace XuGap.MassPolynomial
noncomputable section
open scoped BigOperators

section
open Polynomial
open MeasureTheory Filter

variable {Ω : Type} [MeasurableSpace Ω] (P : Ω → ℝ[X])
    (h : ∀ x : ℝ, Measurable (fun t => (P t).eval x))

theorem remove (p : ℝ[X]) (x : ℝ) (hx : x ≠ 0) :
    p.divX.eval x = (p.eval x - p.eval 0)/x := by
  rw [eq_div_iff hx,eq_sub_iff_add_eq,← coeff_zero_eq_eval_zero]
  have e := congrArg (eval x) (divX_mul_X_add p)
  rwa [eval_add,eval_mul,eval_X,eval_C] at e

include h

theorem remove_measurable (x : ℝ) :
    Measurable (fun t => (P t).divX.eval x) := by
  have a (y : ℝ) (hy : y ≠ 0) : Measurable (fun t => (P t).divX.eval y) := by
    simp only [remove _ y hy]
    exact ((h y).sub (h 0)).div measurable_const
  by_cases z : x = 0
  · subst x
    apply measurable_of_tendsto_metrizable
      (f:=fun (j : ℕ) t => (P t).divX.eval (1/((j:ℝ)+1)))
      (fun j => a _ (by positivity))
    exact tendsto_pi_nhds.mpr (fun t =>
      (P t).divX.continuous.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
  exact a x z

theorem coefficient_measurable (j : ℕ) :
    Measurable (fun t => (P t).coeff j) := by
  induction j generalizing P with
  | zero =>
    simp only [coeff_zero_eq_eval_zero]
    exact h 0
  | succ i ih =>
    simp only [← coeff_divX]
    exact ih (fun t => (P t).divX) (remove_measurable P h)

end

/-! The gauge-weighted coefficients are nonnegative, dominated by the gauge density and integrate term by term. -/
section
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2VacuumSign
open Polynomial
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "d" => ModeProduct.spectrum D
open ActualU2GaugeMass MeasureTheory Filter
variable (j : ℕ)
local notation "law" => linkMeasure n
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)

def density := gaugeDensity β U * (pf U).coeff j

def moment := ∫ A : Config n, density β A j ∂law

theorem borel : Measurable (fun A : Config n => density β A j) := by
  refine (ActualU1GaugeContinuityU01.gaugeDensity_continuous β).measurable.mul
    (coefficient_measurable pf ?_ j)
  intro m
  simp only [value]
  exact Complex.continuous_re.measurable.comp (WeightedTree.vacuum_measurable m)

include lo even

theorem nonnegative : 0 ≤ density β U j := by
  by_cases z : gaugeDensity β U = 0
  · simp [density,z]
  exact mul_nonneg (gauge_density_nonnegative β U) (positive β U z lo even j)

theorem dominated : density β U j ≤ gaugeDensity β U := by
  by_cases z : gaugeDensity β U = 0
  · simp [density,z]
  refine mul_le_of_le_one_right (gauge_density_nonnegative β U) ?_
  have c := truncate_le (positive β U z lo even) j 1 zero_le_one
  rw [at_one β U z lo even,evaluate] at c
  simp only [one_pow,mul_one] at c
  exact (Finset.single_le_sum (fun i _ => positive β U z lo even i)
    (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans c

theorem integrable : Integrable (fun A : Config n => density β A j) law := by
  refine (BareBound.gauge_integrable β).mono' (borel β j).aestronglyMeasurable
    (Eventually.of_forall (fun A => ?_))
  rw [Real.norm_of_nonneg (nonnegative β A lo even j)]
  exact (dominated β A lo even j).trans (le_abs_self _)

theorem moment_nonnegative : 0 ≤ moment (n:=n) β j :=
  integral_nonneg (fun A => nonnegative β A lo even j)

end

end
end XuGap.MassPolynomial
#print axioms XuGap.MassPolynomial.remove
#print axioms XuGap.MassPolynomial.remove_measurable
#print axioms XuGap.MassPolynomial.coefficient_measurable
#print axioms XuGap.MassPolynomial.density
#print axioms XuGap.MassPolynomial.moment
#print axioms XuGap.MassPolynomial.borel
#print axioms XuGap.MassPolynomial.nonnegative
#print axioms XuGap.MassPolynomial.dominated
#print axioms XuGap.MassPolynomial.integrable
#print axioms XuGap.MassPolynomial.moment_nonnegative
