import D4Bridge.ChartDensity
import D4Bridge.FieldParts

/-! Recover the distributional derivative on the full common core from all
integer energy bands. The two parity columns are restored together. -/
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

def chartMap (f : HookFn) (hf : HasCompactSupport f.val) :
    V →ₗ[ℂ] Module.End ℂ J.resolution.smooth :=
  C.readTest false (realSpaceTest f hf) + C.readTest true (realSpaceTest f hf)

theorem chart_apply (v : V) (f : HookFn) (hf : HasCompactSupport f.val) :
    chartMap C f hf v = chartDensity C v f :=
  (chart_test C v f hf).symm

theorem chart_derivative (v : V) (i : Fin 4) (f : HookFn)
    (hf : HasCompactSupport f.val) :
    chartDensity C (currentPartial F i v) f = -chartDensity C v (hookD i f) := by
  have hg := hook_compact_deriv hf i
  rw [chart_core C _ f hf,chart_core C _ _ hg]
  let A := chartCore C (currentPartial F i v) f hf
  let B := chartCore C v (hookD i f) hg
  have h : A.act = (B.scaled (-1)).act := by
    apply corner_detection
    intro n
    have hn : 0 ≤ (n:ℝ) := by positivity
    rw [CoreField.corner_scale,Pi.smul_apply,neg_one_smul]
    exact (chart_corner C hn _ f hf).trans ((fieldAxis_parts C hn v i f hf).trans
      (congrArg Neg.neg (chart_corner C hn _ _ hg).symm))
  change A.act = -B.act
  exact h.trans (neg_one_smul ℂ B.act)

theorem chart_by_parts (v : V) (i : Fin 4) (f : HookFn)
    (hf : HasCompactSupport f.val) :
    chartMap C f hf (currentPartial F i v) = -chartDensity C v (hookD i f) := by
  rw [chart_apply,chart_derivative C v i f hf]

#print axioms XuGap.NativeSchwartz.chartMap
#print axioms XuGap.NativeSchwartz.chart_apply
#print axioms XuGap.NativeSchwartz.chart_derivative
#print axioms XuGap.NativeSchwartz.chart_by_parts
end XuGap.NativeSchwartz
