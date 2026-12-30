import OriginalActualNativePredictorGaugeCovariance851

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.ActualNativeFullPredictorGauge851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePredictorGaugeCovariance851
noncomputable section
variable {n:ℕ} [NeZero n]

/-- Entire actual two-block rooted predictor, including both physical
frame objectives and the literal ordered connector/weighted mean
from their actual native minimizing frames. -/
theorem actualPredictorGauge
    {S T J K I:Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    (site:S→Site n) (site':T→Site n) (root:S) (root':T)
    (p:S→S→J→List Step) (p':T→T→K→List Step)
    (w:J→ℝ) (w':K→ℝ)
    (hp:∀ x y j,endSigned (site x) (p x y j)=site y)
    (hp':∀ x y j,endSigned (site' x) (p' x y j)=site' y)
    (left:I→S) (right:I→T) (path:I→List Step) (v:I→ℝ)
    (he:∀ i,endSigned (site (left i)) (path i)=site' (right i))
    (U:Config n) (g:Site n→SU2)
    (h hg:S→SU2) (h' hg':T→SU2) (Q Qg:SU2)
    (hm:FrameMin site p w root U h)
    (hm':FrameMin site' p' w' root' U h')
    (hu:∀ f,FrameMin site p w root (gauge U g) f→f=hg)
    (hu':∀ f,FrameMin site' p' w' root' (gauge U g) f→f=hg')
    (hQ:BondMin (connector site site' left right path U h h') v Q)
    (hQg:∀ q,BondMin (connector site site' left right path (gauge U g) hg hg') v q→q=Qg) :
    Qg=g (site root)*Q*(g (site' root'))⁻¹ := by
  have hl:=frameUniqueGauge site p w hp U h hg g root hm hu
  have hr:=frameUniqueGauge site' p' w' hp' U h' hg' g root' hm' hu'
  have hX : connector site site' left right path (gauge U g) hg hg' =
      fun i=>g (site root)*connector site site' left right path U h h' i*(g (site' root'))⁻¹ := by
    funext i
    rw [hl,hr,connectorGauge site site' left right path he]
  exact bondUniqueGauge _ v Q Qg (g (site root)) (g (site' root')) hQ
    (fun q hq=>hQg q (hX.symm ▸ hq))

end
end XuGap.ActualNativeFullPredictorGauge851
#print axioms XuGap.ActualNativeFullPredictorGauge851.actualPredictorGauge
