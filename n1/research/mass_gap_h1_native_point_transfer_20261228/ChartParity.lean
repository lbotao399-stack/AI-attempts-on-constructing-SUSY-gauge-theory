import D4Bridge.ChartBracket
import XuGap.DottedOddBound

/-! The spin center separates the two test slots even when the chart
is many-to-one. A zero test need not have a preferred parity. -/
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

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)

def testParity (C : MultipletChart Z F) : Prop :=
  ∀ (p : Bool) (f : SpaceTest), HasCompactSupport ⇑f → ∀ v,
    Z.fields.grade.core * C.readTest p f v * Z.fields.grade.core =
      if p then -C.readTest p f v else C.readTest p f v

omit [MeasurableSpace Λ] in
theorem zero_test_of_parity {p : Bool} {v : V} (h : C.HasParity p v) (f : SpaceTest) :
    C.readTest (!p) f v = 0 := by
  simp only [MultipletChart.readTest, LinearMap.add_apply, LinearMap.smul_apply,
    h.1 (C.test f).1, h.1 (C.test f).2, smul_zero, zero_add]

include A in
theorem test_parity (o : A.tensorFields) (hs : A.statistics) (ho : A.oddStatistics) :
    testParity C := by
  intro p f hf v
  let a := (2 : ℂ)⁻¹ • (v + A.act B.central v)
  let b := (2 : ℂ)⁻¹ • (v - A.act B.central v)
  have ha : C.HasParity false a := by
    apply hs
    simp only [a, map_smul, map_add, A.central_twice o]
    rw [add_comm]
  have hb : C.HasParity true b := by
    apply ho
    simp only [b, map_smul, map_sub, A.central_twice o, ← smul_neg, neg_sub]
  have split : v = a + b := by
    dsimp [a,b]
    module
  rw [split, map_add]
  have ea : C.readTest true f a = 0 := zero_test_of_parity ha f
  have eb : C.readTest false f b = 0 := zero_test_of_parity hb f
  cases p
  · rw [eb, add_zero]
    exact ha.2 f hf
  · rw [ea, zero_add]
    exact hb.2 f hf

#print axioms XuGap.NativeSchwartz.testParity
#print axioms XuGap.NativeSchwartz.zero_test_of_parity
#print axioms XuGap.NativeSchwartz.test_parity
end XuGap.NativeSchwartz
