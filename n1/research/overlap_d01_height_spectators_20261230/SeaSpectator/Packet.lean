import SeaSpectator.Polynomial
import SeaWidths.Measurable

/-! An atomic reading with varying finite support. Pointwise convergence is needed only on terms with nonzero coefficient. -/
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

def packet (S : X → Finset ℝ) (a : X → ℝ → ℂ) (w : X × ℝ → ℂ) (x : X) : ℂ :=
  ∑ c ∈ S x, w (x,c) * a x c

def reads (S : X → Finset ℝ) (a : X → ℝ → ℂ) (w : X × ℝ → ℂ) : Prop :=
  Measurable (packet S a w)

variable {w v : X × ℝ → ℂ}

theorem read_zero (S : X → Finset ℝ) (a : X → ℝ → ℂ) : reads S a (fun _ => 0) := by
  unfold reads packet
  simp only [zero_mul,Finset.sum_const_zero]
  exact measurable_const

theorem read_sum (hw : reads S a w) (hv : reads S a v) :
    reads S a (fun p => w p + v p) := by
  unfold reads packet at *
  simp only [add_mul,Finset.sum_add_distrib]
  exact hw.add hv

theorem read_difference (hw : reads S a w) (hv : reads S a v) :
    reads S a (fun p => w p - v p) := by
  unfold reads packet at *
  simp only [sub_mul,Finset.sum_sub_distrib]
  exact hw.sub hv

theorem read_scale (hw : reads S a w) {g : X → ℂ} (hg : Measurable g) :
    reads S a (fun p => g p.1 * w p) := by
  unfold reads packet at *
  simp only [mul_assoc,← Finset.mul_sum]
  exact hg.mul hw

theorem read_limit {v : ℕ → X × ℝ → ℂ} (hv : ∀ j, reads S a (v j))
    (hl : ∀ x c, c ∈ S x → a x c ≠ 0 →
      Tendsto (fun j => v j (x,c)) atTop (𝓝 (w (x,c)))) : reads S a w := by
  refine measurable_of_tendsto_metrizable (f:=fun j => packet S a (v j)) hv
    (tendsto_pi_nhds.mpr fun x => ?_)
  unfold packet
  refine tendsto_finset_sum _ fun c hc => ?_
  by_cases he : a x c = 0
  · simp only [he, mul_zero]
    exact tendsto_const_nhds
  exact (hl x c hc he).mul_const _

#print axioms XuGap.SeaSpectator.packet
#print axioms XuGap.SeaSpectator.reads
#print axioms XuGap.SeaSpectator.read_zero
#print axioms XuGap.SeaSpectator.read_sum
#print axioms XuGap.SeaSpectator.read_difference
#print axioms XuGap.SeaSpectator.read_scale
#print axioms XuGap.SeaSpectator.read_limit

end XuGap.SeaSpectator
