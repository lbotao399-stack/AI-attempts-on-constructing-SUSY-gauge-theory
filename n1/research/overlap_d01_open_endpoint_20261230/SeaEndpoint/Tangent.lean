import SeaEndpoint.Orbit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The two planar derivatives give both ordered versions of the same integration by parts identity. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
variable (a : Fin 3)
variable {h d : ℝ → ℝ}

theorem turn_dx (u : SU2) (t : ℝ) :
    HasDerivAt (fun r => channel a 0 (u * turn r)) (-channel a 1 (u * turn t)) t := by
  simp_rw [turn_zero,turn_one]
  convert ((Real.hasDerivAt_cos t).const_mul (channel a 0 u)).sub
    ((Real.hasDerivAt_sin t).const_mul (channel a 1 u)) using 1
  ring

theorem turn_dy (u : SU2) (t : ℝ) :
    HasDerivAt (fun r => channel a 1 (u * turn r)) (channel a 0 (u * turn t)) t := by
  simp_rw [turn_one,turn_zero]
  convert ((Real.hasDerivAt_sin t).const_mul (channel a 0 u)).add
    ((Real.hasDerivAt_cos t).const_mul (channel a 1 u)) using 1
  ring

def diffTerm (h d : ℝ → ℝ) (x y : ℝ) := x * h x - y ^ 2 * d x

theorem diff_cont (hc : Continuous h) (dc : Continuous d) (b c : Fin 3) :
    Continuous (fun u => diffTerm h d (channel a b u) (channel a c u)) :=
  ((channel_cont a b).mul (hc.comp (channel_cont a b))).sub
    (((channel_cont a c).pow 2).mul (dc.comp (channel_cont a b)))

theorem diff_first (hd : ∀ x, HasDerivAt h (d x) x) (dc : Continuous d) :
    (∫ u, diffTerm h d (channel a 0 u) (channel a 1 u) ∂gaugeHaar) = 0 := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  refine orbit_mean (F:=fun u => channel a 1 u * h (channel a 0 u))
    ((channel_cont a 1).mul (hc.comp (channel_cont a 0))) (diff_cont a hc dc _ _) ?_
  intro u t
  convert (turn_dy a u t).mul ((hd _).comp t (turn_dx a u t)) using 1
  simp only [diffTerm,Function.comp_apply]
  ring

theorem diff_second (hd : ∀ x, HasDerivAt h (d x) x) (dc : Continuous d) :
    (∫ u, diffTerm h d (channel a 1 u) (channel a 0 u) ∂gaugeHaar) = 0 := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  refine orbit_mean (F:=fun u => -(channel a 0 u * h (channel a 1 u)))
    ((channel_cont a 0).mul (hc.comp (channel_cont a 1))).neg (diff_cont a hc dc _ _) ?_
  intro u t
  convert ((turn_dx a u t).mul ((hd _).comp t (turn_dy a u t))).neg using 1
  simp only [diffTerm,Function.comp_apply]
  ring

#print axioms XuGap.SeaEndpoint.turn_dx
#print axioms XuGap.SeaEndpoint.turn_dy
#print axioms XuGap.SeaEndpoint.diffTerm
#print axioms XuGap.SeaEndpoint.diff_cont
#print axioms XuGap.SeaEndpoint.diff_first
#print axioms XuGap.SeaEndpoint.diff_second

end XuGap.SeaEndpoint
