import D4Bridge.ChartDerivative
import D4Bridge.ChartParity

/-! A label may have the opposite declared parity when its measured operator
vanishes. Locality only needs the parity of the measured test. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable (C : MultipletChart Z F)

theorem chart_even (v : V) (hv : SingleParity F false v) (f : HookFn)
    (hf : HasCompactSupport f.val) :
    chartDensity C v f = Z.fields.hookOperator (C.label false v) f := by
  rw [chart_test C v f hf,Z.fields.hook_compact _ f hf,← C.sample _ (realSpaceTest_compact _ _)]
  have h (g : SpaceTest) : C.readTest true g v = 0 := by
    simp only [MultipletChart.readTest,LinearMap.add_apply,LinearMap.smul_apply,
      show ∀ t, F.smear t true v = 0 from hv,smul_zero,add_zero]
  rw [h,add_zero]
  rfl

theorem compact_even_local (par : testParity C) (v : V) :
    Z.fields.densityLocal (Z.fields.hookOperator (C.label false v)) := by
  intro i g hg f hf sep
  rw [Z.fields.hook_compact _ f hf]
  let t := realSpaceTest f hf
  have ht := realSpaceTest_compact f hf
  let b := C.label false v
  have sup : tsupport t ⊆ tsupport f.val :=
    closure_mono (fun x hx he => hx (show (f.val x:ℂ) = 0 by rw [he]; rfl))
  have loc := Z.fields.localPair b i t g ht hg (fun x hx => sep x (sup hx))
  by_cases hb : Z.fields.parity b = true
  · have h := CoreField.grade_twice _ (Z.fields.odd_even b t)
    rw [if_pos hb] at h
    have eq : C.readTest false t v = (Z.fields.smear b t).act := C.sample t ht false v
    have a := par false t ht v
    rw [eq,h,if_neg (by decide)] at a
    have hz : (Z.fields.smear b t).act = 0 := by
      have m := neg_eq_iff_add_eq_zero.mp a
      rw [← two_smul ℂ] at m
      exact (smul_eq_zero.mp m).resolve_left two_ne_zero
    change Commute (Z.fields.smear b t).act _
    rw [hz]
    exact Commute.zero_left _
  · exact (show (Z.fields.smear b t).act * _ = _ * (Z.fields.smear b t).act by
      simpa [Bool.eq_false_iff.mpr hb] using loc)

theorem chart_local (par : testParity C) {v : V} (hv : SingleParity F false v) :
    Z.fields.densityLocal (chartDensity C v) := by
  intro i g hg f hf sep
  rw [chart_even C v hv f hf]
  exact compact_even_local C par v i g hg f hf sep

#print axioms XuGap.NativeSchwartz.chart_even
#print axioms XuGap.NativeSchwartz.compact_even_local
#print axioms XuGap.NativeSchwartz.chart_local
end XuGap.NativeSchwartz
