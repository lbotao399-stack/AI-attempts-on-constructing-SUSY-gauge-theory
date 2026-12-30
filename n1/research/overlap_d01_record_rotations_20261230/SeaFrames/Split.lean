import Mathlib.MeasureTheory.Function.FactorsThrough
import SeaRecords.Result

/-! A test of a record and one binary coordinate splits into two tests of the original record. The bound holds even for signs missing over a fiber. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {X Y : Type*} [mY : MeasurableSpace Y] {R : X → Y} {d : X → ℂ} {q : X → ℂ}

def augmented (R : X → Y) (d : X → ℂ) (x : X) := (R x, d x)

theorem binary_factor (hq : Measurable[MeasurableSpace.comap (augmented R d) inferInstance] q)
    (hb : ∀ x, ‖q x‖ ≤ 1) :
    ∃ u : Y × ℂ → ℂ, Measurable u ∧ (∀ y, ‖u y‖ ≤ 1) ∧ ∀ x, q x = u (R x,d x) := by
  obtain ⟨v,hv,e⟩ := hq.exists_eq_measurable_comp
  refine ⟨fun y => if ‖v y‖ ≤ 1 then v y else 0,
    Measurable.ite (measurableSet_le hv.norm measurable_const) hv measurable_const, ?_, ?_⟩
  · intro y
    dsimp only
    split
    · assumption
    · simp
  · intro x
    dsimp only
    have ee : q x = v (R x,d x) := congrFun e x
    rw [← ee,if_pos (hb x)]

theorem half_bound {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖(z+w)/2‖ ≤ 1 := by
  rw [norm_div, Complex.norm_two]
  linarith [norm_add_le z w]

theorem split_test (hd : ∀ x, d x = -1 ∨ d x = 1)
    (hq : Measurable[MeasurableSpace.comap (augmented R d) inferInstance] q)
    (hb : ∀ x, ‖q x‖ ≤ 1) :
    ∃ u v : X → ℂ, Measurable[MeasurableSpace.comap R mY] u ∧
      Measurable[MeasurableSpace.comap R mY] v ∧
      (∀ x, ‖u x‖ ≤ 1) ∧ (∀ x, ‖v x‖ ≤ 1) ∧ ∀ x, q x = u x + d x * v x := by
  obtain ⟨w,hw,bw,ew⟩ := binary_factor hq hb
  have hr : Measurable[MeasurableSpace.comap R mY] R := Measurable.of_comap_le le_rfl
  have hf (a : ℂ) : Measurable[MeasurableSpace.comap R mY] (fun x => w (R x,a)) :=
    hw.comp (hr.prodMk measurable_const)
  refine ⟨fun x => (w (R x,1) + w (R x,-1))/2, fun x => (w (R x,1) - w (R x,-1))/2,
    ((hf 1).add (hf (-1))).div_const _, ((hf 1).sub (hf (-1))).div_const _,
    fun x => half_bound (bw _) (bw _), ?_, ?_⟩
  · intro x
    dsimp only
    rw [sub_eq_add_neg]
    exact half_bound (bw _) ((norm_neg _).trans_le (bw _))
  · intro x
    rw [ew]
    rcases hd x with h|h <;> rw [h] <;> ring

#print axioms XuGap.SeaFrames.augmented
#print axioms XuGap.SeaFrames.binary_factor
#print axioms XuGap.SeaFrames.half_bound
#print axioms XuGap.SeaFrames.split_test

end XuGap.SeaFrames
