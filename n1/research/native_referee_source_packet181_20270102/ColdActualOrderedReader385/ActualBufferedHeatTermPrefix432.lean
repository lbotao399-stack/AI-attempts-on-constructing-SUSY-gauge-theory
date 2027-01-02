import ActualBufferedHeatScalarPrefix432
import ActualBufferedHeatPrimalPrefix432
import YM.CF.Phase.BaseState
import YM.CF.Fock.Glacier
/-! Literal original Buffered.Pinning heatTerm and heatNum named
declaration prefix; actual primal, actual cue law and original
reference/seed state. No scalar cutoff or fitted-law identification. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Buffered
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators Topology
open Function Fock Filter NormedSpace SU Lat Lattice Branch Cube Tenant Phase Mir Mir.Trip MeasureTheory Finset Reflect RP Gloss RG WilsonStartup Vale Scroll Spire
attribute [local instance] opCStarAlgebra
variable {m B : Side} {c : Phase.Part m B}
def heatTerm (p : Pinning m B) (W : Scroll m B c) (clip : Clip) (β t e u : ℝ)
    (cut : Foot m B) (f : RP.Test m B) (x : Pack m B) : ℂ :=
  ↑(Nova.primal clip (Domain m B) β t x.1) * (TallyR m B e 0).indicator
    (fun w => (net m B 0 w : ℂ) * Complex.exp (-(1:ℂ)*p.cabin W w) *
      inner ℂ (linearB (CSide m B))
        (acts (f w * quant (n := Xmind m B) (grow (wiel m B cut w.1) u))
          (pairWave (n := Xmind m B) (Phase.pair m B w.1 w.2)))) x
def heatNum (p : Pinning m B) (W : Scroll m B c) (clip : Clip) (β t e u : ℝ)
    (cut : Foot m B) (f : RP.Test m B) : ℂ :=
  ∫ x, heatTerm p W clip β t e u cut f x ∂wheel m B
end YM.CF.Buffered
end
#print axioms YM.CF.Buffered.heatTerm
#print axioms YM.CF.Buffered.heatNum
