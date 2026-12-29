import XuGap.WardWilson
import XuGap.SourceDomain

/-!
# Continuous representatives for link derivatives and measured coefficients
-/

noncomputable section
open Filter
open scoped Matrix Matrix.L2OpNorm Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured

def WilsonOpen {n : ℕ} [NeZero n] (U : Config n) : Prop := ‖slack (wilsonH U)‖ < 1

def innerCut (b : ℝ) : ℝ := min 1 (max 0 (2047-2048*b))

theorem innerCut_continuous : Continuous innerCut :=
  continuous_const.min (continuous_const.max
    (continuous_const.sub (continuous_const.mul continuous_id)))

theorem innerCut_one {b : ℝ} (hb : b ≤ 1023/1024) : innerCut b = 1 := by
  have h : 1 ≤ 2047-2048*b := by linarith
  exact min_eq_left (le_trans h (le_max_right _ _))

theorem innerCut_zero {b : ℝ} (hb : 2047/2048 < b) : innerCut b = 0 := by
  have h : 2047-2048*b ≤ 0 := by linarith
  rw [innerCut,max_eq_left h,min_eq_right zero_le_one]

variable (r : XuGap.ActualU1FiniteRegulator)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : r.gaugeConfig → E}

theorem covered_wilson (h : ∀ U, WilsonOpen U → ContinuousAt f U) : Covered r f := by
  let s : r.gaugeConfig → ℝ := fun U => ‖slack (wilsonH U)‖
  have hs : Continuous s := (smooth_slack.continuous.norm.comp
    XuGap.ActualU1SourceWellDefinedU01.wilsonH_continuous)
  refine ⟨fun U => innerCut (s U) • f U,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro U
    by_cases hu : WilsonOpen U
    · exact (innerCut_continuous.comp hs).continuousAt.smul (h U hu)
    · have he : 2047/2048 < s U := lt_of_lt_of_le (by norm_num) (le_of_not_gt hu)
      apply (continuousAt_const (y := (0:E))).congr
      filter_upwards [hs.continuousAt.eventually (Ioi_mem_nhds he)] with V hv
      simp only [innerCut_zero hv,zero_smul]
  · intro U hu
    have he : innerCut (s U) = 1 := innerCut_one (link_slack hu)
    change f U = innerCut (s U) • f U
    rw [he,one_smul]

theorem covered_along (R : LinkRotation r.geometry.n)
    (h : ∀ U, WilsonOpen U → Along R.flow f U) : Covered r f :=
  covered_wilson r fun U hu => (h U hu).1

theorem covered_velocity (R : LinkRotation r.geometry.n)
    (h : ∀ U, WilsonOpen U → Along R.flow f U) : Covered r (velocity R.flow f) :=
  covered_wilson r fun U hu => (h U hu).2.1

#print axioms XuGap.Measured.WilsonOpen
#print axioms XuGap.Measured.innerCut
#print axioms XuGap.Measured.innerCut_continuous
#print axioms XuGap.Measured.innerCut_one
#print axioms XuGap.Measured.innerCut_zero
#print axioms XuGap.Measured.covered_wilson
#print axioms XuGap.Measured.covered_along
#print axioms XuGap.Measured.covered_velocity

end XuGap.Measured
