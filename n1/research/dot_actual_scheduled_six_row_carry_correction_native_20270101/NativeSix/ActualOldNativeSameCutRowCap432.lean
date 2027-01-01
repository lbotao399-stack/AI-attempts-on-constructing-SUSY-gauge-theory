import ActualOldNativeSamePhysicalRows432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {n:ℕ}[NeZero n]{A B:Type}[Fintype A][Fintype B]
/-- Actual complete retained same-level row, using exact cut physical
entry and native endpoint mass. No additional cut-vs-flat error in
the absolute cap; each lifted path counted once at its true endpoint. -/
theorem actualOldNativeSameCutRowCap432
    (F:FlatSymbol A B)(η K:ℝ)(hη:0<η)(hK:0≤K)
    (hc:∀z a b,|actualPhysicalFourierCoefficient F z a b|≤
      K*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (U:Config n)(R:ℕ)(x:Site n)(a:A)(ca:Fin 3):
    ∑y:Site n×B×Fin 3,|actualCanonicalGaugeCoefficient F U R x y.1 a y.2.1 ca y.2.2|≤
      (3*(Fintype.card B:ℝ)*K)*actualOldNativeLiftGeom432 η:=by
  let H:=actualOldNativeExpProfile432 η K
  have hH:Summable H:=actualOldNativeExponentialLiftSummable432 η K hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeExpProfile432];positivity
  calc
    _≤∑y:Site n×B×Fin 3,∑'z:LiftVector,if endSigned x (canonicalRoute z)=y.1 then H z else 0:=
      Finset.sum_le_sum (fun y _=>actualOldNativeSameCutAbsEntry432 F U R x y.1 a y.2.1 ca y.2.2 H hH h0
        (fun z=>by simpa [H,actualOldNativeExpProfile432,actualOldNativeContourLengthEq432] using hc z a y.2.1))
    _≤(Fintype.card (B×Fin 3):ℝ)*∑'z:LiftVector,H z:=
      actualOldNativeSameLevelRowIndicatorMass432 x H hH h0
    _=_:=by
      rw [show H=fun z=>K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)) from rfl,
        actualOldNativeExpLiftMass432 η K hη]
      simp [Fintype.card_prod] <;> ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameCutRowCap432
