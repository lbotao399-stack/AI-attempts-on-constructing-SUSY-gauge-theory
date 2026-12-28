import D4Bridge.FilterTelescope
import XuGap.NestedShell

/-! A test of the measured orbit and a compact transfer multiplier share
the same approximating waves. There is no operator-norm bound on the
sum of the absolute values of their coefficients. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {A : Momentum → Y} {E : ℝ} (T : TransferBand E A)

def testPhase (f : SpaceTest) (k : Momentum) : ℂ :=
  ∫ x, f x * offsetPhase k x

def onRing (f g : SpaceTest) (s : ℝ) : Y :=
  ∫ x, f x • T.shift x (shellRead g s A)

omit [CompleteSpace Y] in
theorem ring_cost (f g : SpaceTest) (s : ℝ) :
    ‖onRing T f g s‖ ≤ (∫ x, ‖f x‖) * ‖shellRead g s A‖ := by
  apply convolution_L1 volume _ f.integrable
  intro x
  exact ((T.shift x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (T.norm x))

theorem ring_limit (a : RegularBand A) (f g : SpaceTest) (s : ℝ) :
    Tendsto (fun n => T.waves.eval n (fun k => testPhase f k * g (s⁻¹ • k)))
      atTop (𝓝 (onRing T f g s)) := by
  have hc (k : Momentum) := (offsetPhase_smooth k).continuous
  have hi (k : Momentum) :
      Integrable (fun x => f x * (offsetPhase k x * g (s⁻¹ • k))) := by
    simp_rw [← mul_assoc]
    exact (phase_times f.integrable (hc k)
      (fun _ => by simp [offsetPhase,Complex.norm_exp])).mul_const _
  have e := T.waves.test f.integrable (fun k => (hc k).mul continuous_const) hi
    (fun n x => (T.modulated a g s x).2 n) (fun x => (T.modulated a g s x).1)
  simpa only [← mul_assoc,integral_mul_const,testPhase,onRing] using e

theorem ring_step (a : RegularBand A) (f : SpaceTest) (s : ℝ) :
    onRing T f centerTest.test s - onRing T f centerTest.test (s/4) =
      onRing T f centerRing.test s := by
  refine tendsto_nhds_unique
    ((ring_limit T a f _ _).sub (ring_limit T a f _ _)) ((ring_limit T a f _ _).congr' ?_)
  filter_upwards with n
  simp only [FiniteWaves.eval,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e : (s/4)⁻¹ = 4*s⁻¹ := by rw [div_eq_mul_inv,mul_inv_rev,inv_inv]
  change (testPhase f _ * (centerTest.f _ - centerTest.f ((4:ℝ) • _))) • _ = _
  rw [mul_sub,sub_smul,smul_smul (4:ℝ),e]
  rfl

theorem ring_plateau (a : RegularBand A) (f : SpaceTest) {s : ℝ}
    (hs : 0 < s) (h : E ≤ s) :
    onRing T f centerTest.test s = ∫ x, f x • A x := by
  have hc (k : Momentum) := (offsetPhase_smooth k).continuous
  have hi (k : Momentum) : Integrable (fun x => f x * offsetPhase k x) :=
    phase_times f.integrable (hc k) (fun _ => by simp [offsetPhase,Complex.norm_exp])
  have ht := T.waves.test f.integrable hc hi T.bounded T.limit
  refine tendsto_nhds_unique (ring_limit T a f _ s) (ht.congr' ?_)
  filter_upwards with n
  apply Finset.sum_congr rfl
  intro i _
  have hb : ‖s⁻¹ • T.waves.freq n i‖ ≤ 4 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hs.le,inv_mul_eq_div,div_le_iff₀ hs]
    linarith [T.size n i]
  change _ = (testPhase f _ * centerTest.f _) • _
  rw [centerTest_one hb,mul_one]
  rfl

#print axioms XuGap.NativeSchwartz.testPhase
#print axioms XuGap.NativeSchwartz.onRing
#print axioms XuGap.NativeSchwartz.ring_cost
#print axioms XuGap.NativeSchwartz.ring_limit
#print axioms XuGap.NativeSchwartz.ring_step
#print axioms XuGap.NativeSchwartz.ring_plateau
end XuGap.NativeSchwartz
