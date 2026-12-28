import D4Bridge.CornerDetection
import D4Bridge.FieldAxis
import XuGap.RealSmear

/-! Use the two parity labels of the given chart. The linear extensions of the
densities are needed only on compact tests. -/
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

def chartDensity (v : V) : Density J.resolution.smooth :=
  Z.fields.hookOperator (C.label false v) + Z.fields.hookOperator (C.label true v)

def chartCore (v : V) (f : HookFn) (hf : HasCompactSupport f.val) :
    CoreField J.resolution.smooth :=
  (Z.fields.smear (C.label false v) (realSpaceTest f hf)).plus
    (Z.fields.smear (C.label true v) (realSpaceTest f hf))

theorem chart_core (v : V) (f : HookFn) (hf : HasCompactSupport f.val) :
    chartDensity C v f = (chartCore C v f hf).act := by
  rw [chartDensity,LinearMap.add_apply,Z.fields.hook_compact _ f hf,Z.fields.hook_compact _ f hf]
  rfl

theorem chart_test (v : V) (f : HookFn) (hf : HasCompactSupport f.val) :
    chartDensity C v f = C.readTest false (realSpaceTest f hf) v +
      C.readTest true (realSpaceTest f hf) v := by
  rw [chart_core C v f hf]
  exact congrArg₂ (· + ·) (C.sample _ (realSpaceTest_compact f hf) false v).symm
    (C.sample _ (realSpaceTest_compact f hf) true v).symm

theorem chart_corner {d : ℝ} (hd : 0 ≤ d) (v : V) (f : HookFn) (hf : HasCompactSupport f.val) :
    (chartCore C v f hf).corner physicalUnit d =
      ∫ x, f.val x • fieldAxis C v d x := by
  have a (p : Bool) : Integrable
      (fun x => f.val x • physicalPoint (Z.fields.form (C.label p v)) d x) :=
    ((hook_smooth f).continuous.smul (Z.point_continuous _ hd)).integrable_of_hasCompactSupport
      hf.smul_right
  rw [chartCore,CoreField.corner_plus,Pi.add_apply,
    Z.smear_corner _ _ _ (realSpaceTest_compact _ _) hd,
    Z.smear_corner _ _ _ (realSpaceTest_compact _ _) hd]
  simp only [fieldAxis_part C hd,smul_add,physicalUnit,mul_one]
  rw [integral_add (a false) (a true)]
  simp_rw [← Complex.coe_smul]
  rfl

#print axioms XuGap.NativeSchwartz.chartDensity
#print axioms XuGap.NativeSchwartz.chartCore
#print axioms XuGap.NativeSchwartz.chart_core
#print axioms XuGap.NativeSchwartz.chart_test
#print axioms XuGap.NativeSchwartz.chart_corner
end XuGap.NativeSchwartz
