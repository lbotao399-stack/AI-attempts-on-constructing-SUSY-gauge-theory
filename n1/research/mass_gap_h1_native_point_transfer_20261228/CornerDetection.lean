import XuGap.SliceAlgebra
import XuGap.ChartMotion

/-! Detect an unbounded field by its positive diagonal cuts. First fix the input
and remove the output cutoff. Only then apply the common-domain adjoint. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}

theorem corner_detection (A B : CoreField J.resolution.smooth)
    (h : ∀ n : ℕ, A.corner (S:=J) physicalUnit n = B.corner (S:=J) physicalUnit n) :
    A.act = B.act := by
  have eq (k : ℕ) (v : H) :
      A.act ((J.input k).includeBand v) = B.act ((J.input k).includeBand v) := by
    let a := (J.input k).includeBand v
    apply Subtype.ext
    refine tendsto_nhds_unique_of_eventuallyEq (J.cut_tendsto (A.act a))
      (J.cut_tendsto (B.act a)) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have ha : (J.input n).includeBand (a:H) = a := by
      apply Subtype.ext
      change J.cut n (J.cut k v) = _
      rw [← ContinuousLinearMap.mul_apply,J.larger _ _ (by exact_mod_cast hn)]
      rfl
    have r := DFunLike.congr_fun (h n) (a:H)
    change J.cut (n*(1:ℝ)) (A.act ((J.input (n*(1:ℝ))).includeBand (a:H))) =
      J.cut (n*(1:ℝ)) (B.act ((J.input (n*(1:ℝ))).includeBand (a:H))) at r
    rwa [mul_one,ha] at r
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left]
  let y := A.act x - B.act x
  change ⟪(A.act x : H),(y : H)⟫_ℂ - ⟪(B.act x : H),(y : H)⟫_ℂ = 0
  rw [A.formal,B.formal,sub_eq_zero]
  refine tendsto_nhds_unique_of_eventuallyEq
    ((J.cut_tendsto (x : H)).inner (tendsto_const_nhds (x := (A.back y : H))))
    ((J.cut_tendsto (x : H)).inner (tendsto_const_nhds (x := (B.back y : H)))) ?_
  exact Eventually.of_forall fun n => by
    change ⟪((J.input n).includeBand x : H),(A.back y : H)⟫_ℂ =
      ⟪((J.input n).includeBand x : H),(B.back y : H)⟫_ℂ
    rw [← A.formal,← B.formal,eq]

#print axioms XuGap.NativeSchwartz.corner_detection
end XuGap.NativeSchwartz
