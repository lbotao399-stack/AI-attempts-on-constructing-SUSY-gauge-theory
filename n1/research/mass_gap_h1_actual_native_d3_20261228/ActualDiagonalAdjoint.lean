import XuGap.ActualDiagonalOp
import XuGap.ActualNativeFormalAdjoint
import XuGap.ActualOriginalPositiveColumn
noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H) (e:ℕ→ℝ) (hp:∀ n,0<e n) (U:Ultrafilter ℕ)
theorem ActualDiagonalOp.formal (A B:ActualDiagonalOp S e)
    (h:∀ i (x y:S.resolution.smooth),⟪(A.F i x:H),(y:H)⟫_ℂ=⟪(x:H),(B.F i y:H)⟫_ℂ)
    (x y:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth):
    ⟪(A.native hp U x:Hilbert U S e (fun n=>(hp n).le)),(y:Hilbert U S e (fun n=>(hp n).le))⟫_ℂ=
    ⟪(x:Hilbert U S e (fun n=>(hp n).le)),(B.native hp U y:Hilbert U S e (fun n=>(hp n).le))⟫_ℂ :=by
  exact nativeRapid_formal U S e (fun n=>(hp n).le) hp (A.blocks hp) (B.blocks hp)
    A.degree B.degree (actualDiagonalRow S e hp A.F A.degree A.raw).rows
    (actualDiagonalRow S e hp B.F B.degree B.raw).rows
    (fun l m i u v=>originalNativeBlock_formal S e A.F B.F h l m i u v) x y
#print axioms XuGap.ActualUltraPreHilbert.ActualDiagonalOp.formal
end ActualUltraPreHilbert
end XuGap
