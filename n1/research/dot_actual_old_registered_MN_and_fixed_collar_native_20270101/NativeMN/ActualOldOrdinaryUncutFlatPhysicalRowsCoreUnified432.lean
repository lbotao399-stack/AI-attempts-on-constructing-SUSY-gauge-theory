import ActualOldRegisteredOrdinaryInputCoreUnified432
import ActualOldBareHistoryDefinitionCore432
import ActualOldNativeCurvatureAdjointCore432
/-! The literal uncut flat matrices of the original registered physical
ordinary rows. Every freely lifted displacement read and actual Fourier
coefficient is the one used in the cut source. At flat the physical
color adjoint is I. Full analytic summability/reindex is separate.
No arbitrary flat matrix or local isometry. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
noncomputable section

theorem actualOldFlatSignedTransport432{n:ℕ}[NeZero n](x:Site n)(p:List Step):
    signedTransport (fun _=>1) x p=1:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    cases s <;> simp [signedTransport,stepUnit,ih]

theorem actualOldFlatGaugeTransportEntry432{n:ℕ}[NeZero n](x:Site n)(p:List Step)(a b:Fin 3):
    gaugeTransportEntry (fun _=>1) x p a b=(if a=b then 1 else 0):=by
  unfold gaugeTransportEntry
  rw [actualOldFlatSignedTransport432]
  have he:=congrArg (fun M:Matrix (Fin 3) (Fin 3) ℂ=>(M a b).re) adjoint_one
  by_cases h:a=b <;> simpa [adMatrix,Matrix.one_apply,h] using he

/-- Literal same-level uncut flat physical row. The actual finite
cut source truncates precisely these lifted z with true canonical
route length≤R. The endpoint hit remains the real periodic lattice. -/
def actualOldUncutFlatCanonical432{A B:Type}{n:ℕ}[NeZero n](F:FlatSymbol A B)
    (x y:Site n)(a:A)(b:B)(ca cb:Fin 3):ℝ:=by
  classical
  exact ∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then
    actualPhysicalFourierCoefficient F z a b*(if ca=cb then 1 else 0) else 0

/-- Literal mixed centered cell row: true parent, centered integer
residue and coefficient of actual MfCell, same as registeredOrdinaryMf.
No extra L^4. -/
def actualOldUncutFlatMf432{n m:ℕ}[NeZero n][NeZero m]
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (x:Site n)(y:Site m)(a b:HistDoubledTwo)(ca cb:Fin 3):ℝ:=
  by
  classical
  let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
  exact ∑'z:LiftVector,if registeredCellHit (nativeCenteredParent step.L x) z y then
    actualPhysicalFourierCoefficient (restrictActualRealMomentum (actualOrdinaryMfCell S step row r)) z a b*
      (if ca=cb then 1 else 0) else 0

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val

def actualOldUncutFlatM432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants):Matrix (InputRow F B) (CC C) ℝ:=
  let S:=actualOldDiagonalHistory432 steps
  fun a b=>match a with
    | .inl f=>actualOldUncutFlatMf432 S step row f.1.1 b.1.1
      (registeredDoubledFace f.1.2 f.2.1) (registeredDoubledFace b.1.2 b.2.1) f.2.2 b.2.2
    | .inr q=>actualOldUncutFlatCanonical432 (restrictActualRealMomentum (actualOrdinaryMn S step row))
      q.1.1 b.1.1 q.1.2 (registeredDoubledFace b.1.2 b.2.1) q.2 b.2.2

def actualOldUncutFlatN432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants):Matrix K (CC C) ℝ:=
  let S:=actualOldDiagonalHistory432 steps
  fun a b=>actualOldUncutFlatCanonical432 (restrictActualRealMomentum (actualOrdinaryN S step row))
    a.1 b.1.1 a.2.1 (registeredDoubledFace b.1.2 b.2.1) a.2.2 b.2.2

def actualOldUncutFlatFineEll432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants):Matrix (F×Fin 3) (F×Fin 3) ℝ:=
  let S:=actualOldDiagonalHistory432 steps
  fun a b=>actualOldUncutFlatCanonical432
    (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot))
    a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2

def actualOldUncutFlatCoarseEll432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants):Matrix (C×Fin 3) (C×Fin 3) ℝ:=
  let S:=actualOldDiagonalHistory432 steps
  fun a b=>actualOldUncutFlatCanonical432
    (restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step)
      row.σout row.cdout row.outRoot)) a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldUncutFlatM432
#print axioms Step17Source.Occupied.Marked.actualOldUncutFlatN432
