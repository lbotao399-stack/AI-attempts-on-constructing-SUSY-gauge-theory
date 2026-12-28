import XuGap.TransferBand
import XuGap.AverageOperator
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace XuGap
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable {A : Momentum → Y} {e : ℝ}
theorem actualShell_timeAverage_bound (a : RegularBand A) (T : TransferBand e A)
    (f : TimeTest) (g : 𝓢(Momentum,ℂ)) (τ : ℝ) (v : Momentum) :
    ‖shellRead g τ (fun x => ∫ t, f t • A (t • v+x))‖ ≤
      (∫ t, ‖f t‖)*‖shellRead g τ A‖ := by
  obtain ⟨M,hM⟩ := a.bdd
  have hM0 : 0 ≤ M := (norm_nonneg (A 0)).trans (hM 0)
  let F (x : Momentum) (t : ℝ) := inverseKernel g x • (f t • A (t • v+shellShift τ x))
  have hI : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hmajor : Integrable (fun z : Momentum × ℝ => ‖inverseKernel g z.1‖*‖f z.2‖*M)
        (volume.prod volume) :=
      ((inverseKernel g).integrable.norm.mul_prod f.integrable.norm).mul_const M
    have hcont : Continuous (Function.uncurry F) :=
      ((inverseKernel g).continuous.comp continuous_fst).smul
        ((f.continuous.comp continuous_snd).smul
          (a.cont.comp ((continuous_snd.smul continuous_const).add
            ((shellShift_cont τ).comp continuous_fst))))
    refine hmajor.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    change ‖inverseKernel g z.1 • (f z.2 • A (z.2 • v+shellShift τ z.1))‖ ≤ _
    rw [norm_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)) (norm_nonneg _)
  have hEq : shellRead g τ (fun x => ∫ t, f t • A (t • v+x)) =
      ∫ t, f t • shellRead g τ (fun y => A (t • v+y)) := by
    unfold shellRead
    calc
      _ = ∫ x, ∫ t,F x t := by
        apply integral_congr_ae
        filter_upwards with x
        unfold F
        rw [integral_smul]
      _ = ∫ t,∫ x,F x t := integral_integral_swap hI
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with t
        unfold F
        simp_rw [smul_comm (inverseKernel g _) (f t),integral_smul]
  rw [hEq]
  simp_rw [T.translate a g τ]
  exact convolution_L1 volume f f.integrable (fun t => by simpa using (T.shift (t • v)).le_of_opNorm_le (T.norm _) (shellRead g τ A))
#print axioms XuGap.actualShell_timeAverage_bound
end XuGap
