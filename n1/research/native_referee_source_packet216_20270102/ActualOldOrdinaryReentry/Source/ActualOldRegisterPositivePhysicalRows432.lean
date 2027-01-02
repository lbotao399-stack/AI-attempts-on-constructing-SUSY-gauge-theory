import ActualOldRegisterPositiveRowsUnified432
import ActualOldRegisteredMixedLiteralDefs432
import OriginalActualSixPhysicalRows851
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
abbrev RegisteredFace (n:ℕ):=Site n × HistTwo
abbrev RegisteredBond (m:ℕ):=Link m
abbrev RegisteredComplement (m:ℕ):=Site m × HistComplement × Fin 3

def orderedFaceAxis (I:HistTwo)(j:Fin 2):Fin 4:=
  if j=0 then I.val.min' (by
    have h:=I.property
    exact Finset.card_pos.mp (by omega))
  else I.val.max' (by
    have h:=I.property
    exact Finset.card_pos.mp (by omega))
def registeredDoubledFace (I:HistTwo)(j:Fin 2):HistDoubledTwo:=
  if j=0 then .inl I else .inr I
variable {n m:ℕ}[NeZero n][NeZero m]
def registeredOrdinaryMf (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(c:ActualOrdinaryRowConstants)
    (Ubar:Config n)(R:ℕ)(x:Site n)(y:Site m)
    (a b:HistDoubledTwo)(ca cb:Fin 3):ℝ:=by
  classical
  exact ∑ u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
    if registeredCellHit (nativeCenteredParent step.L x) z y then
      actualOrdinaryMfPhysicalPath S step c r z Ubar R x
        (canonicalRoute (registeredMixedDisplacement step.L r z)) a b ca cb else 0

/-- Native output same-level blocks use the same physical W and physical
length cutoff transported to output units, not a flat norm replacement. -/
def registeredOutEll (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(W:Config m)(Rout:ℕ):
    Matrix (RegisteredFace m×Fin 3) (RegisteredFace m×Fin 3) ℝ:=
  fun a b=>actualCanonicalGaugeCoefficient
    (restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step)
      c.σout c.cdout c.outRoot)) W Rout a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2

def registeredMn (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(W:Config m)(Rout:ℕ)
    (a:BC (RegisteredBond m))(b:CC (RegisteredFace m)):ℝ:=
  actualCanonicalGaugeCoefficient (restrictActualRealMomentum (actualOrdinaryMn S step c))
    W Rout a.1.1 b.1.1 a.1.2 (registeredDoubledFace b.1.2 b.2.1) a.2 b.2.2



end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.registeredOrdinaryMf
