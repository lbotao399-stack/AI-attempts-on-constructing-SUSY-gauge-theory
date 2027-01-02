import ExactContacts.ContactLower

/-!
# The clover-adjusted subtraction leaves exactly the positive leaf scatter
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

theorem scatter_read (hn : 4 ≤ n) (ha : 0 < a) (x : Site n) (U : Config n) :
    defect a x (adjusted a 0 1 1 0) (-(a ^ (-7 : ℝ) : ℝ) * (3/4:ℂ)) U =
      ((a ^ (-7 : ℝ) * scatter U x 0 1 / 16 : ℝ) : ℂ) := by
  rw [defect,orderedTest,ordered_clover hn ha U x (by decide : (0:Fin 4) ≠ 1)]
  simp only [map_add,map_sub,map_smul,map_one,smul_eq_mul,mul_one,chargeSpin_literal,show
    (!![0,-1,0,0;1,0,0,0;0,0,0,1;0,0,-1,0] : Matrix (Fin 4) (Fin 4) ℂ) 1 0 = 1 from rfl,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem scatter_read_norm (hn : 4 ≤ n) (ha : 0 < a) (x : Site n) (U : Config n) :
    ‖defect a x (adjusted a 0 1 1 0) (-(a ^ (-7 : ℝ) : ℝ) * (3/4:ℂ)) U‖ =
      a ^ (-7 : ℝ) * scatter U x 0 1 / 16 := by
  have h := scatter_nonneg U x 0 1
  rw [scatter_read hn ha,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem scatter_cont (x : Site n) : Continuous fun U => scatter U x 0 1 := by
  have v (p : Fin 4) := LatticeDag.Compact.holonomy_continuous (cloverLeaves 0 1 p) x
  refine continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun i _ => ?_
  have c := (v p).sub (v p).star
  have t := continuous_finset_sum (Finset.univ : Finset (Fin 4)) fun j _ => (v j).sub (v j).star
  exact (((traceReal_continuous.comp (continuous_const.mul c)).neg).sub
    (continuous_const.mul (traceReal_continuous.comp
      (continuous_const.mul (continuous_const.smul t))))).pow 2

end ExactContacts.Fluctuation
