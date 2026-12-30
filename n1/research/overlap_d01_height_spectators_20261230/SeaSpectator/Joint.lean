import SeaSpectator.Rectangles

/-! A Borel criterion for finite complex measures. It uses no measurable enumeration of the atoms. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
variable {X : Type*} [MeasurableSpace X]
variable {S : X → Finset ℝ} {a : X → ℝ → ℂ}

def chart (S : X → Finset ℝ) (a : X → ℝ → ℂ) : Prop :=
  reads S a (fun _ => 1) ∧ ∀ b : ℝ, reads S a (fun p => if p.2 < b then 1 else 0)

theorem simple_read (h : chart S a) (g : SimpleFunc (X × ℝ) ℂ) :
    reads S a (fun p => g p) := by
  have e : (fun p => g p) = fun p => ∑ y ∈ g.range, y * bit (g ⁻¹' {y}) p := by
    funext p
    rw [Finset.sum_eq_single_of_mem (g p) (g.mem_range_self p)]
    · simp [bit]
    · intro y _ hy
      simp [bit, Ne.symm hy]
  rw [e]
  refine read_range (w:=fun y p => y * bit (g ⁻¹' {y}) p) (fun y => ?_) _
  exact read_scale (g:=fun _ => y) (read_bits h.1 h.2 _ (g.measurableSet_fiber y)) measurable_const

theorem joint (h : chart S a) {w : X × ℝ → ℂ} (hw : Measurable w) :
    reads S a w := by
  have hh := hw.stronglyMeasurable
  exact read_limit (v:=fun j p => hh.approx j p) (fun j => simple_read h _) fun x c _ _ =>
    hh.tendsto_approx (x,c)

theorem pull_chart {Y : Type*} [MeasurableSpace Y] {g : Y → X}
    (h : chart S a) (hg : Measurable g) :
    chart (fun y => S (g y)) (fun y => a (g y)) :=
  by
    have hu : Measurable (packet S a (fun _ => 1)) := h.1
    have hb : ∀ b : ℝ, Measurable (packet S a (fun p => if p.2 < b then 1 else 0)) := h.2
    exact ⟨hu.comp hg,fun b => (hb b).comp hg⟩

#print axioms XuGap.SeaSpectator.chart
#print axioms XuGap.SeaSpectator.simple_read
#print axioms XuGap.SeaSpectator.joint
#print axioms XuGap.SeaSpectator.pull_chart

end XuGap.SeaSpectator
