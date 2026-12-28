import D4Bridge.LocalStressTest

/-! One normalized time profile suffices. Use the original compact
spatial cutoff at each radius, before taking any matrix elements. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ContDiff ENat
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {K : Set Momentum} {r R : ℝ}

def fixedTimeBump : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def fixedTime : ℝ → ℝ := fixedTimeBump.normed volume

theorem fixed_support (hr : 1 ≤ r) : Function.support fixedTime ⊆ Set.Icc (-r) r := by
  intro x hx
  rw [fixedTime,ContDiffBump.support_normed_eq,Metric.mem_ball,dist_zero_right,
    Real.norm_eq_abs] at hx
  exact abs_le.mp ((show |x| < 1 from hx).le.trans hr)

def timeProfile (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) : Hook.S :=
  Hook.mk (fun x => h (x 0)) (hh.comp (contDiff_apply ℝ ℝ 0))

def ordinaryWindow (R : ℝ) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) : HookFn :=
  toChartTest (Hook.χ R * timeProfile h hh)

def fixedWindow (R : ℝ) : HookFn :=
  ordinaryWindow R fixedTime fixedTimeBump.contDiff_normed

theorem ordinary_value (R : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (x : Momentum) :
    (ordinaryWindow R h hh).val x = (hookChi R).val x * h (timePart x) := by
  rw [hookChi_apply]
  rfl

theorem fixed_compact (hr : 1 ≤ r) : HasCompactSupport (fixedWindow r).val := by
  have hp : 0 < r := by linarith
  refine HasCompactSupport.of_support_subset_isCompact (hookInside_compact r) ?_
  intro x hx
  change (ordinaryWindow r fixedTime _).val x ≠ 0 at hx
  rw [ordinary_value,mul_ne_zero_iff] at hx
  exact ⟨abs_le.mpr (fixed_support hr hx.2),
    le_of_not_gt fun h => hx.1 (hookChi_zero hp x h.le)⟩

theorem lowered_time (B : RaisedStress Y K) (j : Fin 4) (f : Hook.S) :
    lowered B j 0 f = B.T j 0 (toChartTest f) := by
  rw [lowered,LinearMap.smul_apply,show Hook.sg 0 = 1 by rfl,one_smul]
  rfl

theorem ordinary_stable (B : RaisedStress Y K) (hk : K ⊆ localCone r)
    (hR : 1 ≤ R) (hρ : 2*r < R) :
    Hook.StressAction (lowered B) (fun j => B.T j 0 (fixedWindow R)) R := by
  refine Hook.stress_from_one (ρ:=r) (by linarith) hρ (lowered_local B hk)
    (lowered_conserve B) ?_
  exact ⟨fixedTime,timeProfile fixedTime fixedTimeBump.contDiff_normed,
    fixedTimeBump.contDiff_normed,fixed_support hR,fixedTimeBump.integral_normed,
    fun _ => rfl,fun j => lowered_time B j _⟩

#print axioms XuGap.NativeSchwartz.fixedTimeBump
#print axioms XuGap.NativeSchwartz.fixedTime
#print axioms XuGap.NativeSchwartz.fixed_support
#print axioms XuGap.NativeSchwartz.timeProfile
#print axioms XuGap.NativeSchwartz.ordinaryWindow
#print axioms XuGap.NativeSchwartz.fixedWindow
#print axioms XuGap.NativeSchwartz.ordinary_value
#print axioms XuGap.NativeSchwartz.fixed_compact
#print axioms XuGap.NativeSchwartz.lowered_time
#print axioms XuGap.NativeSchwartz.ordinary_stable
end XuGap.NativeSchwartz
