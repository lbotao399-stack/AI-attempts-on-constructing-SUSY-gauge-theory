import SrpClaim

/-!
# The fourth power in the exponent absorbs each fixed polynomial loss
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

open MeanScaling
variable {x r : ℕ → ℝ} {δ : ℝ}

theorem loglog_top (h : Tendsto x atTop atTop) :
    Tendsto (fun q => loglog (x q)) atTop atTop := by
  have t := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h)
  exact tendsto_atTop_mono (fun q => le_add_of_nonneg_left zero_le_one) t

theorem polynomial_power (x C : ℝ) :
    (polynomial x) ^ C = Real.exp (C * loglog x ^ 3) := by
  rw [polynomial,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm]

theorem error_zero : ErrorClaim := by
  intro x h C
  simp only [polynomial_power,error,← Real.exp_add]
  have k := loglog_top h
  refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun y => ?_)
  filter_upwards [k.eventually (eventually_ge_atTop 1),
    k.eventually (eventually_ge_atTop (C+1)),k.eventually (eventually_ge_atTop (-y))]
    with q hp hq hy
  change C * loglog (x q) ^ 3 + -(loglog (x q) ^ 4) ≤ y
  have p : 0 ≤ loglog (x q) := zero_le_one.trans hp
  have l := mul_le_mul_of_nonneg_right hq (pow_nonneg p 3)
  have e : loglog (x q) ≤ loglog (x q) ^ 3 := by
    simpa using pow_le_pow_right₀ hp (show 1 ≤ 3 by decide)
  linarith

#print axioms ShortSchedule.loglog_top
#print axioms ShortSchedule.polynomial_power
#print axioms ShortSchedule.error_zero
end ShortSchedule
