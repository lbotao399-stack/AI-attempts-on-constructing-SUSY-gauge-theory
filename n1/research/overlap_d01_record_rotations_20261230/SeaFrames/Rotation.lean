import SeaFrames.Charge

/-! One simultaneous change of variables in the original testing integral. Only the field coordinate moves. -/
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
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {g : Frames s.reference.geometry.n} {a b : ℂ} {u : Family s}

def shiftPoint (g : Frames s.reference.geometry.n) (p : Field s × ℝ) : Field s × ℝ :=
  (gauge g p.1, p.2)

theorem shift_measurable (g : Frames s.reference.geometry.n) :
    Measurable (shiftPoint (s := s) g) :=
  ((product_law g).measurable.comp measurable_fst).prodMk measurable_snd

include hs in
theorem rotate_observed
    (hf : ∀ U, f (gauge g U) = a • pull g (v U))
    (hw : ∀ U, w (gauge g U) = b • pull g (u U))
    (q : Spectator s) (U : Field s) :
    observed s f (pairedFamily s w) q (gauge g U) =
      (a * star b) * observed s v (pairedFamily s u) (q ∘ shiftPoint g) U := by
  unfold observed SeaSpectator.packet SeaSpectator.support
  rw [same_heights, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [rotate_charge hs hf hw hc, mul_left_comm]
  rfl

include hs in
theorem rotate_value
    (hf : ∀ U, f (gauge g U) = a • pull g (v U))
    (hw : ∀ U, w (gauge g U) = b • pull g (u U))
    (q : Spectator s) :
    value s f (pairedFamily s w) q =
      (a * star b) * value s v (pairedFamily s u) (q ∘ shiftPoint g) := by
  unfold value links
  rw [← gauge_integral g (observed s f (pairedFamily s w) q)]
  simp_rw [rotate_observed hs hf hw]
  rw [integral_const_mul, mul_div_assoc]

#print axioms XuGap.SeaFrames.shiftPoint
#print axioms XuGap.SeaFrames.shift_measurable
#print axioms XuGap.SeaFrames.rotate_observed
#print axioms XuGap.SeaFrames.rotate_value

end XuGap.SeaFrames
