import SeaEndpoint.OneThird

/-! The marked coefficient tested at a freely varying group argument is jointly measurable. A uniform disk bound controls the two product measures used below. -/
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
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)

abbrev Test := SU2 × ℝ → ℂ

def hold (s : ActualU1ResidualStage) (φ : Test) (u : SU2) : Spectator s :=
  fun P => φ (u,P.2)

def lifted (s : ActualU1ResidualStage) (f w : Family s) (φ : Test)
    (u : SU2) (U : Field s) := observed s f w (hold s φ u) U

theorem hold_meas {φ : Test} (hφ : Measurable φ) (u : SU2) :
    Measurable (hold s φ u) := hφ.comp (measurable_const.prodMk measurable_snd)

include hs in
theorem lifted_meas (hf : Controlled s f A) (hw : Controlled s w B)
    {φ : Test} (hφ : Measurable φ) :
    Measurable (Function.uncurry (lifted s f w φ)) := by
  have e := pull_chart (actual_chart hs hf.meas hw.meas)
    (measurable_snd : Measurable (Prod.snd : SU2 × Field s → Field s))
  exact joint e (hφ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

include hs in
theorem lifted_int (hf : Controlled s f A) (hw : Controlled s w B)
    {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1)
    (k : SU2 × Field s → SU2) (hk : Measurable k) :
    Integrable (fun z => lifted s f w φ (k z) z.2) (gaugeHaar.prod (links s)) := by
  have h : Integrable (fun z : SU2 × Field s => (1:ℝ) * densityTV s f w z.2)
      (gaugeHaar.prod (links s)) :=
    (integrable_const (1:ℝ)).mul_prod (density_integrable hs hf hw)
  apply h.mono' ((lifted_meas hs hf hw hφ).comp (hk.prodMk measurable_snd)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z =>
    point_bound hs (q:=hold s φ (k z)) (fun _ _ c _ => bφ (_,c)) f w z.2

#print axioms XuGap.SeaEndpoint.Test
#print axioms XuGap.SeaEndpoint.hold
#print axioms XuGap.SeaEndpoint.lifted
#print axioms XuGap.SeaEndpoint.hold_meas
#print axioms XuGap.SeaEndpoint.lifted_meas
#print axioms XuGap.SeaEndpoint.lifted_int

end XuGap.SeaEndpoint
