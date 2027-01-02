import ActualOldRegisterPositivePhysicalRows432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
variable {m:ℕ} [NeZero m]
def registeredN (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(W:Config m)(Rout:ℕ)
    (a:RegisteredComplement m)(b:CC (RegisteredFace m)):ℝ:=
  actualCanonicalGaugeCoefficient (restrictActualRealMomentum (actualOrdinaryN S step c))
    W Rout a.1 b.1.1 a.2.1 (registeredDoubledFace b.1.2 b.2.1) a.2.2 b.2.2


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.registeredN
