import XuGap.ActualStationaryPredictorRow948

/-! One original rooted coarse predictor bond: same actual left/right
frames and connector. Product path weights retain each sample. -/
noncomputable section
namespace XuGap.ActualStationaryRootedConnector948
open XuGap.NativePTransitions947 XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryPathForceJets948 XuGap.ActualStationaryTreePath948
open XuGap.ActualStationaryFramePredictor948 XuGap.ActualStationaryPredictorRow948

def rootedConnector {I J K L C:Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype C]
    [Nonempty I] [Nonempty J]
    (R:PairRegister I K) (S:PairRegister J L)
    (r i:I) (s j:J) (T:PredRow C (R.site i) (S.site j)) :
    PredRow (((I×K×K)×C)×(J×L×L)) (R.site r) (S.site s) :=
  composeRow (composeRow (frameRow R r i) T) (reverseRow (frameRow S s j))

theorem rootedConnector_read {I J K L C:Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype C]
    [Nonempty I] [Nonempty J]
    (R:PairRegister I K) (S:PairRegister J L)
    (r i:I) (s j:J) (T:PredRow C (R.site i) (S.site j)) (A:LinkLog) :
    (rootedConnector R S r i s j T).read A=
      (frameFirst R A i-frameFirst R A r)+T.read A-(frameFirst S A j-frameFirst S A s) := by
  rw [rootedConnector,composeRow_read,composeRow_read,reverseRow_read,frameRow_read,frameRow_read,sub_eq_add_neg]
  abel

end XuGap.ActualStationaryRootedConnector948
end
#print axioms XuGap.ActualStationaryRootedConnector948.rootedConnector_read
