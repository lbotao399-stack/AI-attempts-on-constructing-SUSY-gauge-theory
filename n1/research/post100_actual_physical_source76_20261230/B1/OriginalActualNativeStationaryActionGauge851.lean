import OriginalActualNativeFullPredictorGauge851
import OriginalActualNativePathTangentBound948

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.ActualNativeStationaryActionGauge851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePredictorGaugeCovariance851 ActualNativeSignedPathStokes948
  ActualNativeOrderedPathAnalyticJet851 ActualNativePathTangentBound948
  ActualNativeNonabelianPathStokes948
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ} [NeZero n]

/-- A genuine transported closed native curvature, with actual ordered
comparison path from the placement anchor to the plaquette. -/
def transportedLoop (U:Config n) (x:Site n) (p q:List Step) : SU2 :=
  signedTransport U x p * signedTransport U (endSigned x p) q *
    (signedTransport U x p)⁻¹

theorem transportedLoopGauge (U:Config n) (g:Site n→SU2) (x:Site n)
    (p q:List Step) (hq:endSigned (endSigned x p) q=endSigned x p) :
    transportedLoop (gauge U g) x p q =
      g x*transportedLoop U x p q*(g x)⁻¹ := by
  unfold transportedLoop
  rw [transportGauge,transportGauge,hq]
  group

/-- Actual skew plaquette coordinate as an anti-Hermitian matrix in
the native fundamental representation (factor 1/2 retained). -/
def skew (u:SU2) : Mat2 :=
  (1/2:ℂ) • (fundamental u-fundamental u⁻¹)

def conjugate (g:SU2) (k:Mat2) : Mat2 :=
  fundamental g*k*fundamental g⁻¹

theorem skewGauge (g u:SU2) : skew (g*u*g⁻¹)=conjugate g (skew u) := by
  unfold skew conjugate
  simp only [fundamental_mul,mul_inv_rev,inv_inv,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_sub,Matrix.sub_mul]
  congr 1
  noncomm_ring

/-- A directly evaluated original curvature path occurrence: its
matrix value transforms at the actual common placement anchor. -/
theorem transportedSkewGauge (U:Config n) (g:Site n→SU2) (x:Site n)
    (p q:List Step) (hq:endSigned (endSigned x p) q=endSigned x p) :
    skew (transportedLoop (gauge U g) x p q) =
      conjugate (g x) (skew (transportedLoop U x p q)) := by
  rw [transportedLoopGauge U g x p q hq,skewGauge]

/-- Each C_n r_n native translation term contracts the literal
transported curvature arguments by its actual invariant tensor.
Only this actual tensor invariance (not separate gauge covariance
of the entire action term) is supplied. -/
theorem curvatureTermGauge {I:Type} (U:Config n) (g:Site n→SU2) (x:Site n)
    (p q:I→List Step) (hq:∀ i,endSigned (endSigned x (p i)) (q i)=endSigned x (p i))
    (F:(I→Mat2)→ℝ) (hF:∀ r z,F (fun i=>conjugate r (z i))=F z) :
    F (fun i=>skew (transportedLoop (gauge U g) x (p i) (q i))) =
      F (fun i=>skew (transportedLoop U x (p i) (q i))) := by
  calc
    _ = F (fun i=>conjugate (g x) (skew (transportedLoop U x (p i) (q i)))) := by
      congr 1
      funext i
      exact transportedSkewGauge U g x (p i) (q i) (hq i)
    _ = _ := hF _ _

/-- Actual noise cost uses the prescribed coarse link and its
actual rooted predictor at the same two root endpoints. -/
theorem noiseCostGauge (V Q l r:SU2) :
    groupCost ((l*V*r⁻¹)*(l*Q*r⁻¹)⁻¹)=groupCost (V*Q⁻¹) := by
  rw [show (l*V*r⁻¹)*(l*Q*r⁻¹)⁻¹=l*(V*Q⁻¹)*l⁻¹ by group,costConjugate]

/-- For genuine rooted tree competitors the gauge transformation is
block-constant on tree edges, so the original tree slice is preserved. -/
def OnTreeSlice (U:Config n) (tree:Finset (Link n)) : Prop :=
  ∀ e∈tree,U e=1

theorem treeSliceGauge (U:Config n) (g:Site n→SU2) (tree:Finset (Link n))
    (h:OnTreeSlice U tree) (hg:∀ e∈tree,g e.1=g (advance e.1 e.2)) :
    OnTreeSlice (gauge U g) tree := by
  intro e he
  simp [gauge,h e he,hg e he]

theorem gaugeInverse (U:Config n) (g:Site n→SU2) :
    gauge (gauge U g) (fun x=>(g x)⁻¹)=U := by
  funext e
  simp only [gauge,inv_inv]
  group

end
end XuGap.ActualNativeStationaryActionGauge851
#print axioms XuGap.ActualNativeStationaryActionGauge851.transportedLoopGauge
#print axioms XuGap.ActualNativeStationaryActionGauge851.skewGauge
#print axioms XuGap.ActualNativeStationaryActionGauge851.transportedSkewGauge
#print axioms XuGap.ActualNativeStationaryActionGauge851.curvatureTermGauge
#print axioms XuGap.ActualNativeStationaryActionGauge851.noiseCostGauge
#print axioms XuGap.ActualNativeStationaryActionGauge851.treeSliceGauge
#print axioms XuGap.ActualNativeStationaryActionGauge851.gaugeInverse
