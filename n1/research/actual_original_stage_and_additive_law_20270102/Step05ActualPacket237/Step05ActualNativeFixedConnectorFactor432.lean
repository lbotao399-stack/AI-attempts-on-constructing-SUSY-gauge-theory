import Step05ActualNativeMat2StarCLM432
import Step05ActualNativeFixedOuterUniformPrice432
import Step05ActualNativeBasedBankUniformJet432

/-! Exact fixed matrix map for the original selected connector:
rooted left sample times literal ordered straight line times rooted
right sample inverse. In SU2 the inverse is the isometric real-linear
matrix adjoint. This map is fixed before all lattice periods. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology

def rawTopNativeFixedConnectorFactor432(p:Mat2×(Mat2×Mat2)):Mat2:=
  p.1*p.2.1*rawTopNativeMat2StarCLM432 p.2.2

theorem rawTopNativeFixedConnectorSmooth432:ContDiff ℝ ⊤ rawTopNativeFixedConnectorFactor432:=by
  unfold rawTopNativeFixedConnectorFactor432
  exact (contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).mul
    (rawTopNativeMat2StarCLM432.contDiff.comp (contDiff_snd.comp contDiff_snd))

theorem rawTopNativeFixedConnectorExact432(F P R:SU2):
    rawTopNativeFixedConnectorFactor432 (fundamental F,(fundamental P,fundamental R))=
      fundamental (F*P*R⁻¹):=by
  unfold rawTopNativeFixedConnectorFactor432
  change fundamental F*fundamental P*star (fundamental R)=_
  rw [←fund_inv,←fund_mul,←fund_mul]

theorem rawTopNativeFixedConnectorPrice432:
    ∃B:ℝ,1≤B∧∀(E:Type)[NormedAddCommGroup E][NormedSpace ℝ E],
      ∀(f:E→Mat2×(Mat2×Mat2))(x:E),f x=(1,(1,1))→ContDiffAt ℝ ⊤ f x→∀D:ℝ,1≤D→
      (∀ i : ℕ, 1 ≤ i → i ≤ 4 →  ‖iteratedFDeriv ℝ i f x‖≤D^i)→
      ∀ k : ℕ, 1 ≤ k → k ≤ 4 →  ‖iteratedFDeriv ℝ k (rawTopNativeFixedConnectorFactor432∘f) x‖≤(B*D)^k:=
  rawTopNativeFixedOuterUniformPrice432 rawTopNativeFixedConnectorFactor432 (1,(1,1))
    rawTopNativeFixedConnectorSmooth432.contDiffAt
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeMat2StarNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedConnectorSmooth432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedConnectorExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedConnectorPrice432
