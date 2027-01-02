import ActualBufferedHeatScalarPrefix432
import YM.CF.Phase.BaseState
import YM.CF.Fock.Glacier
/-! Original Gloss.Year amplitudeF/ratioRF literal declarations, not
full Year module. Separate from pinned terminal Pinning heatTerm.
Same unpinned cabinQ, net, original pairWave and raw heat. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.RP.Str
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators Topology
open Function Fock Filter NormedSpace SU Lat Lattice Branch Cube Tenant Phase Mir Mir.Trip MeasureTheory Sample Finset Reflect Gloss
attribute [local instance] opCStarAlgebra
variable {m B : Side}
noncomputable def amplitudeF {c : Phase.Part m B} (W : Scroll m B c) (l : Foot m B) (β t a : ℝ) (f : Test m B) (x : Pack m B) :=
    ((net m B β x):ℂ)*Complex.exp (-(a:ℂ)*cabinQ W x)*inner ℂ (linearB (CSide m B)) (acts (f x*quant (n:=Xmind m B) (grow (wiel m B l x.1) t)) (pairWave (n:=Xmind m B) (pair m B x.1 x.2)))
def ratioRF {c : Phase.Part m B} (W : Scroll m B c) (e β τ k : ℝ) (l : Foot m B) (f : Test m B) := (TallyR m B e β).indicator (amplitudeF W l β τ k f)
end YM.CF.RP.Str
end
#print axioms YM.CF.RP.Str.amplitudeF
#print axioms YM.CF.RP.Str.ratioRF
