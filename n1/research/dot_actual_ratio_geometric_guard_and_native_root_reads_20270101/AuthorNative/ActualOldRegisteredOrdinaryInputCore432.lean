import ActualOldOrdinaryComplementDefinitionCore432
import ActualOldNativeSelectorDistanceCore432
import OriginalActualPhysicalRowInputCore851
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
structure ActualPhysicalRowScalars where
  bf:ℝ
  t:ℝ
  bc:ℝ
  tc:ℝ
  rsel:ℝ

variable {n m:ℕ} [NeZero n] [NeZero m]

def registeredFaceDistance (x y:RegisteredFace n):ℝ:=
  XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
    (toNativeSite y.1) (toNativeSite x.1)

/-- Actual ordinary Input: ell raw U; M_f copied Ubar; N_s/M_n and
ell' fixed W. Re-evaluate only ell and raw group slots when varying U.
No numerical ell/M/N matrix is an external argument. -/
def registeredOrdinaryInput (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U Ubar:Config n)(W:Config m)(Q:RegisteredBond m→SU2)(R:ℕ):
    Input (n:=n) (m:=m) (F:=RegisteredFace n) (B:=RegisteredBond m)
      (C:=RegisteredFace m) (K:=RegisteredComplement m) where
  U:=U
  V:=W
  fx:=Prod.fst
  fμ:=fun a=>orderedFaceAxis a.2 0
  fν:=fun a=>orderedFaceAxis a.2 1
  cx:=Prod.fst
  cμ:=fun a=>orderedFaceAxis a.2 0
  cν:=fun a=>orderedFaceAxis a.2 1
  bond:=id
  Q:=Q
  cd:=c.cdfine
  bf:=v.bf
  t:=v.t
  κ:=step.κ
  cdc:=c.cdout
  bc:=v.bc
  tc:=v.tc
  rsel:=v.rsel
  df:=registeredFaceDistance
  dc:=registeredFaceDistance
  ell:=fun a b=>actualCanonicalGaugeCoefficient
    (restrictActualRealMomentum (actualEllSymbol S c.σfine c.cdfine c.fineRoot))
      U R a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2
  ellc:=registeredOutEll S step c W (R/step.L)
  M:=fun a b=>match a with
    | .inl f=>registeredOrdinaryMf S step c Ubar R f.1.1 b.1.1
        (registeredDoubledFace f.1.2 f.2.1) (registeredDoubledFace b.1.2 b.2.1) f.2.2 b.2.2
    | .inr q=>registeredMn S step c W (R/step.L) q b
  N:=registeredN S step c W (R/step.L)


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.registeredOrdinaryInput
