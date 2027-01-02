import ExactContacts.WarmRatio

/-!
# The exact exponential majorant for complex changes of a positive Wilson integral
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

theorem exp_majorant (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  have d := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp ℂ z)
  have e := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp ℝ ‖z‖)
  simp only [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    ←Complex.exp_eq_exp_ℂ,←Real.exp_eq_exp_ℝ] at d e
  exact d.norm_le_of_bounded e fun i => by rw [norm_div,norm_pow,Complex.norm_natCast]

def wilson (β : ℝ) (z : ℂ) :=
  ∫ U, Complex.exp (-z*(deficit P U : ℂ)) * (l.W β U:ℂ) ∂linkMeasure n

theorem wilson_error (β : ℝ) (z : ℂ) :
    ‖l.wilson β z - (l.Z β:ℂ)‖ ≤
      (∫ U, Real.exp (‖z‖ * deficit P U)*l.W β U ∂linkMeasure n) - l.Z β := by
  have j := (((continuous_const (y:=-z)).mul
    (Complex.continuous_ofReal.comp (deficit_continuous P))).cexp.mul
    (Complex.continuous_ofReal.comp (l.cont β))).integrable_of_hasCompactSupport
      (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  dsimp only [Function.comp_apply] at j
  have i : Integrable (fun U => (l.W β U : ℂ)) (linkMeasure n) := (l.integrable β).ofReal
  have h := exp_int P ‖z‖ (l.cont β)
  rw [wilson,Z,←integral_complex_ofReal,←integral_sub j i,
    ←integral_sub h (l.integrable β)]
  apply norm_integral_le_of_norm_le (h.sub (l.integrable β))
  refine .of_forall fun U => ?_
  dsimp only
  rw [Pi.sub_apply,←sub_one_mul,norm_mul,Complex.norm_of_nonneg (l.nn _ _),←sub_one_mul]
  apply mul_le_mul_of_nonneg_right _ (l.nn _ _)
  exact (exp_majorant _).trans_eq (by rw [norm_mul,norm_neg,Complex.norm_of_nonneg (deficit_nonneg _ _)])

end TiltLaw

end ExactContacts.Curvature
