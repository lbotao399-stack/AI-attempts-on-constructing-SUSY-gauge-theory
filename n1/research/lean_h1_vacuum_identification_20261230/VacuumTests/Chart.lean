import VacuumTests.Kernel
import D4Bridge.PointDetect

/-! The point chart embeds into the original Hilbert space once its two grades are detectable. The chart's label selector itself need not be linear. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

open NativeSchwartz

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

variable (C : MultipletChart Z F)

def chartState : V →ₗ[ℂ] H where
  toFun v := column Z (C.label false v) + column Z (C.label true v)
  map_add' v w := by
    apply ext_inner_left ℂ
    intro x
    simp only [inner_add_right,column_element]
    exact C.point_add (J.buffered x) Z.fields.vacuum v w
  map_smul' z v := by
    apply ext_inner_left ℂ
    intro x
    simp only [RingHom.id_apply,inner_smul_right,inner_add_right,column_element]
    exact C.point_scale (J.buffered x) Z.fields.vacuum z v

theorem chart_eq (v : V) (c : ι →₀ ℂ) :
    chartState C v = state Z c ↔ ∀ a b, C.point v a b = labelValue Z a b c := by
  let r : ι →₀ ℂ := Finsupp.single (C.label false v) 1 + Finsupp.single (C.label true v) 1
  have e : chartState C v = state Z r := by
    simp only [chartState,LinearMap.coe_mk,AddHom.coe_mk,r,map_add,state,
      Finsupp.linearCombination_single,one_smul]
  rw [e,same_state]
  simp only [r,map_add,labelValue,Finsupp.linearCombination_single,one_smul,MultipletChart.point]

theorem label_eq (v : V) (i : ι) :
    chartState C v = column Z i ↔ ∀ a b, C.point v a b = (Z.fields.form i).read 0 a b := by
  simpa only [state,labelValue,Finsupp.linearCombination_single,one_smul] using
    chart_eq C v (Finsupp.single i 1)

theorem cover_iff : pointLabels C ↔ ∀ i, column Z i ∈ LinearMap.range (chartState C) := by
  exact forall_congr' fun i => exists_congr fun v => (label_eq C v i).symm

theorem chart_injective (par : testParity C) (det : slotDetection C) :
    Function.Injective (chartState C) := by
  intro v w h
  let r : ι →₀ ℂ := Finsupp.single (C.label false w) 1 + Finsupp.single (C.label true w) 1
  have e : chartState C w = state Z r := by
    apply (chart_eq C w r).mpr
    intro a b
    simp only [r,map_add,labelValue,Finsupp.linearCombination_single,one_smul,MultipletChart.point]
  apply point_ext par det
  simpa only [r,map_add,labelValue,Finsupp.linearCombination_single,one_smul,
    MultipletChart.point] using (chart_eq C v r).mp (h.trans e)

#print axioms XuGap.VacuumTests.chartState
#print axioms XuGap.VacuumTests.chart_eq
#print axioms XuGap.VacuumTests.label_eq
#print axioms XuGap.VacuumTests.cover_iff
#print axioms XuGap.VacuumTests.chart_injective

end XuGap.VacuumTests
