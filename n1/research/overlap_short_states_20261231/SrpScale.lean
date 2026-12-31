import SrpError

/-!
# The logarithmic scale relation absorbs the loss at every positive power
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

theorem below (h : Tendsto x atTop atTop) (C : ℝ) (p : 0 < δ) :
    ∀ᶠ q in atTop, C * loglog (x q) ^ 3 ≤ δ * x q := by
  have z : Tendsto (fun q => |C| * (Real.log (x q) ^ 3 / x q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero,mul_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp h).const_mul |C|
  filter_upwards [z.eventually (gt_mem_nhds p),h.eventually (eventually_gt_atTop 1),
    (loglog_top h).eventually (eventually_ge_atTop 0)] with q hq u w
  have v := Real.log_pos u
  have a : loglog (x q) ≤ Real.log (x q) := by
    unfold loglog
    linarith [Real.log_le_sub_one_of_pos v]
  rw [← mul_div_assoc] at hq
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg w 3)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w a 3) (abs_nonneg C)).trans
      ((div_lt_iff₀ (zero_lt_one.trans u)).mp hq).le)

theorem damp (s : Schedule x r) (C : ℝ) (p : 0 < δ) :
    Tendsto (fun q => polynomial (x q) ^ C * r q ^ δ) atTop (𝓝 0) := by
  obtain ⟨A,B,b,v⟩ := s.ratio
  have e : 0 < B * δ / 2 := by positivity
  have t : Tendsto (fun q => C * loglog (x q) ^ 3 + Real.log (r q) * δ) atTop atBot := by
    refine tendsto_atBot.mpr fun y => ?_
    filter_upwards [v,below s.grows C e,
      s.grows.eventually (eventually_ge_atTop ((A * δ - y) / (B * δ / 2)))] with q u l a
    rw [u]
    linarith [(div_le_iff₀ e).mp a]
  refine (Real.tendsto_exp_atBot.comp t).congr fun q => ?_
  rw [Function.comp_apply,Real.exp_add,polynomial_power,Real.rpow_def_of_pos (s.pos q)]

theorem small : SmallClaim := by
  intro x r s
  refine ⟨?_,fun C _ p => damp s C p⟩
  simpa using damp s 0 (show (0:ℝ) < 1 from zero_lt_one)

#print axioms ShortSchedule.below
#print axioms ShortSchedule.damp
#print axioms ShortSchedule.small
end ShortSchedule
