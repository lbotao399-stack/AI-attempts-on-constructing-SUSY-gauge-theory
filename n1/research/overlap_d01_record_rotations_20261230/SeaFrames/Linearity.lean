import SeaFrames.Switch
import SeaFrames.Reports

/-! Adding observed tests preserves the complex sign before taking the outer norm. -/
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
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)

include hs in
theorem value_sum (hf : Controlled s f A) (hw : Controlled s w B)
    {q r : Spectator s} (hq : Measurable q) (hr : Measurable r)
    (bq : ∀ P, ‖q P‖ ≤ 1) (br : ∀ P, ‖r P‖ ≤ 1) :
    value s f w (fun P => q P + r P) = value s f w q + value s f w r := by
  have e : observed s f w (fun P => q P + r P) =
      fun U => observed s f w q U + observed s f w r U := by
    funext U
    simp only [observed, SeaSpectator.packet, add_mul, Finset.sum_add_distrib]
  unfold value
  rw [e, integral_add (observed_integrable hs hf hw hq (M:=1) (fun U _ c _ => bq (U,c)))
    (observed_integrable hs hf hw hr (M:=1) (fun U _ c _ => br (U,c))), add_div]

theorem pair_ne {a b : Fin 3} (hne : x ≠ y) :
    (x,a) ≠ (y,b) := fun h => hne (congrArg Prod.fst h)

#print axioms XuGap.SeaFrames.value_sum
#print axioms XuGap.SeaFrames.pair_ne

end XuGap.SeaFrames
