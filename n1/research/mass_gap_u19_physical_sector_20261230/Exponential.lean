import LatticeDag.Split.Partition
import XuGap.ActualU1GaugeContinuityU01

/-! Complex coupling at a fixed lattice size. The bounded multiplier
argument works with the undivided signed fermionic integrand. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace PhysicalSector

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {L g : X → ℂ}

theorem multiply_continuous (hc : Continuous L) (hg : Integrable g μ) :
    Integrable (fun x => L x * g x) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hg.bdd_mul hc.aestronglyMeasurable ⟨C, fun x => hC x (Set.mem_univ x)⟩

theorem exponential_integrable (hc : Continuous L) (β : ℂ) :
    Integrable (fun x => Complex.exp (β * L x) * g x) μ ↔ Integrable g μ := by
  constructor
  · intro h
    have c : Continuous (fun x => Complex.exp (-(β * L x))) := by fun_prop
    have e : (fun x => Complex.exp (-(β * L x)) * (Complex.exp (β * L x) * g x)) = g := by
      funext x
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    exact e ▸ multiply_continuous c h
  exact multiply_continuous (by fun_prop)

theorem exponential_derivative (hc : Continuous L) (hg : Integrable g μ) (β : ℂ) :
    HasDerivAt (fun z => ∫ x, Complex.exp (z * L x) * g x ∂μ)
      (∫ x, Complex.exp (β * L x) * L x * g x ∂μ) β := by
  let D (z : ℂ) (x : X) := Complex.exp (z * L x) * L x
  have cd : Continuous (fun p : ℂ × X => D p.1 p.2) := by unfold D; fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall β 1).prod (isCompact_univ (X := X))).exists_bound_of_continuousOn
    cd.continuousOn
  have d : Continuous (D β) := by unfold D; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => Complex.exp (z * L x) * g x) (F' := fun z x => D z x * g x)
    (show (0 : ℝ) < 1 by norm_num)
    (Eventually.of_forall fun z => ((exponential_integrable hc z).mpr hg).aestronglyMeasurable)
    ((exponential_integrable hc β).mpr hg) (multiply_continuous d hg).aestronglyMeasurable
    ?_ (hg.norm.const_mul C) ?_).2
  · refine Eventually.of_forall fun x z hz => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hC (z,x) ⟨Metric.ball_subset_closedBall hz, Set.mem_univ _⟩) (norm_nonneg _)
  · refine Eventually.of_forall fun x z _ => ?_
    simpa only [one_mul, id_eq, D] using
      (((hasDerivAt_id' z).mul_const (L x)).cexp.mul_const (g x))

theorem integral_derivatives (hc : Continuous L) (hg : Integrable g μ) (k : ℕ) (β : ℂ) :
    Integrable (fun x => Complex.exp (β * L x) * (L x ^ k * g x)) μ ∧
    iteratedDeriv k (fun z => ∫ x, Complex.exp (z * L x) * g x ∂μ) β =
      ∫ x, Complex.exp (β * L x) * (L x ^ k * g x) ∂μ := by
  refine ⟨(exponential_integrable hc β).mpr (multiply_continuous (hc.pow k) hg), ?_⟩
  induction k generalizing β with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih,
      (exponential_derivative hc (multiply_continuous (hc.pow k) hg) β).deriv]
    simp only [pow_succ', mul_assoc]

#print axioms PhysicalSector.multiply_continuous
#print axioms PhysicalSector.exponential_integrable
#print axioms PhysicalSector.exponential_derivative
#print axioms PhysicalSector.integral_derivatives
end PhysicalSector
