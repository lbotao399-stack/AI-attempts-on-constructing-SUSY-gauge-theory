import Su2Weighted.Analytic

/-! Analyticity in the original link entries, including every occurrence of the transport and its transpose. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem analytic_link (Z : Links n) (e : Link n) :
    AnalyticAt ℂ (fun W : Links n => W e) Z :=
  (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Link n => ColorM) e).analyticAt _

theorem analytic_word (Z : Links n) (L : List (Link n)) :
    AnalyticAt ℂ (fun W => word W L) Z := by
  induction L with
  | nil => exact analyticAt_const
  | cons e L h => exact (analytic_link Z e).fun_mul h

theorem analytic_avg (Z : Links (n*3)) : AnalyticAt ℂ avg Z := by
  apply analytic_matrix
  intro i j
  simp only [avg_at]
  split
  · exact analyticAt_const.fun_mul (analytic_entry (analytic_word Z _) _ _)
  exact analyticAt_const

variable [NeZero n]

theorem analytic_hop (Z : Links n) (μ : Fin 4) :
    AnalyticAt ℂ (fun W => hopLink W μ) Z := by
  apply analytic_matrix
  intro i j
  simp only [hopLink,blockShift,Matrix.smul_apply,fiberColor,Matrix.kronecker,
    Matrix.kroneckerMap]
  split
  · exact analyticAt_const.fun_smul (analyticAt_const.fun_mul
      (analytic_entry (analytic_link Z _) _ _))
  exact analyticAt_const

theorem analytic_wilson (Z : Links n) : AnalyticAt ℂ wilson Z := by
  unfold wilson kernel
  refine analyticAt_const.fun_mul (analyticAt_const.fun_add ?_)
  apply Finset.analyticAt_sum (f:=fun μ W =>
    (1 - (1/2:ℂ) • (hopLink W μ + (hopLink W μ)ᵀ)) +
      liftSpin (gammaSpin μ) * ((1/2:ℂ) • (hopLink W μ - (hopLink W μ)ᵀ)))
  intro μ _
  have h := analytic_hop Z μ
  have k := analytic_transpose h
  exact (analyticAt_const.fun_sub (analyticAt_const.fun_smul (h.fun_add k))).fun_add
    (analyticAt_const.fun_mul (analyticAt_const.fun_smul (h.fun_sub k)))

theorem analytic_full {Z : Links (n*3)} (m : ℝ) (hs : ‖slack (wilson Z)‖ < 1) :
    AnalyticAt ℂ (full m) Z :=
  (analytic_dirac m (analytic_wilson Z) hs).fun_add
    (analytic_product (analytic_transpose (analytic_avg Z)) (analytic_avg Z))

theorem analytic_ball {β m M : ℝ} {U : Config (n*3)}
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    {Z : Links (n*3)} (hz : ‖Z-actual U‖ ≤ width M) :
    AnalyticAt ℂ (full m) Z ∧ AnalyticAt ℂ (fun W => (full m W)⁻¹) Z := by
  have hs := (plain_ball h (hz.trans (width_small (hm.trans hM)))).2
  have ha := analytic_full m (hs.trans_lt (by norm_num))
  exact ⟨ha,analytic_inverse ha (chart_unit h hm hM hz)⟩

end XuGap.Su2Construction.Weighted
end
