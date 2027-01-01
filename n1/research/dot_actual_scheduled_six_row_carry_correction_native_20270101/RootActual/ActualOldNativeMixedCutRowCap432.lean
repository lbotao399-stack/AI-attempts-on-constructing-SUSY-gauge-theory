import ActualOldNativeMixedPhysicalRows432
/-! Mixed actual registered copied-field rows. Every finite source is
the true physical raw centered parent/residue, with full signed lifts. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (Ubar:Config N.val)(R r:ℕ)(δ:ℝ)
local notation "rr(" x ")" =>registeredResidue step.L step.hL x
local notation "mp(" x "," z ")" =>canonicalRoute (registeredMixedDisplacement step.L
  (actualCenteredMidResidue step.L (rr(x))) z)
local notation "Fibre"=>HistDoubledTwo×Fin 3

variable (η K:ℝ)(hη:0<η)(hK:0≤K)
variable (hc:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      K/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)))
variable (hNM:N.val=step.L*M.val)
include hη hK hc

theorem actualOldNativeMixedCutRowCap432(x:Site N.val)(a:Fibre):
    ∑y:Site M.val×Fibre,|registeredOrdinaryMf S step row Ubar R x y.1 a.1 y.2.1 a.2 y.2.2|≤
    36*(K/(step.L:ℝ)^2)*actualOldNativeLiftGeom432 η:=by
  let H:=actualOldNativeExpProfile432 η (K/(step.L:ℝ)^2)
  have hH:Summable H:=actualOldNativeExponentialLiftSummable432 η _ hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeExpProfile432];positivity
  calc
    _≤∑y:Site M.val×Fibre,∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y.1 then H z else 0:=
      Finset.sum_le_sum (fun y _=>actualOldNativeMixedCutAbsEntry432 S step row Ubar R x y.1 a.1 y.2.1 a.2 y.2.2 H hH h0
        (fun z=>by simpa [H,actualOldNativeExpProfile432,actualOldNativeContourLengthEq432] using hc (rr(x)) z a.1 y.2.1))
    _≤36*∑'z:LiftVector,H z:=actualOldNativeMixedRowIndicatorMass432 step x H hH h0
    _=_:=by rw [show H=fun z=>K/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)) from rfl,actualOldNativeExpLiftMass432 η (K/(step.L:ℝ)^2) hη];ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedCutRowCap432
