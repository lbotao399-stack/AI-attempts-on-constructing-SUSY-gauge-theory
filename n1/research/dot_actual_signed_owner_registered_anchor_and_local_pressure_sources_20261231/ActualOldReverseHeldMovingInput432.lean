import ActualOldReverseHeldWeightedAffineOwnerValues432
import ActualOldAllChannelCopiedAffineRows432

/-! Literal actual current reverse Input on the old ordinary
chronology. The raw field is A0.rawNative on the one Used chart;
M_f uses same copied Ubar, ell raw U, ell'/M_n/N the same actual
held output V. Qraw is the genuine moving raw tagged physical
predictor (not copied T.physicalPredictor, not repaired field).
No separate numerical M/N/ell supplied. True corrected HDelta
and actual tagged raw Q source still required. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualPhysicalRowPriceBinding851
  ActualSixPhysicalRows851 ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "R" => ActualOldAllChannelInputRow432 N M

def actualOldReverseHeldMovingInput432
    (A0:ActualOrdinaryHeldPhysicalCoordinates N I R)
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (V:Config M.val)(cutC:Paper.Lattice M)
    (Qraw:(A0.used→ℝ)→Config M.val)(cut:ℕ)(z:A0.used→ℝ)(h:H):
    Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
      (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val):=
  registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v
    (actualOldOrdinarySignedNativeField432 N A0.cut (A0.rawNative z) h)
    (actualOldOrdinarySignedNativeField432 N A0.cut A0.Ubar h)
    (actualOldOrdinarySignedNativeField432 M cutC V h)
    (actualOldOrdinarySignedNativeField432 M cutC (Qraw z) h) cut

theorem actualOldReverseHeldMovingInputRaw432
    (A0:ActualOrdinaryHeldPhysicalCoordinates N I R)
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (V:Config M.val)(cutC:Paper.Lattice M)
    (Qraw:(A0.used→ℝ)→Config M.val)(cut:ℕ)(z:A0.used→ℝ)(h:H):
    let X:=actualOldReverseHeldMovingInput432 A0 steps step row v V cutC Qraw cut z h
    X.U=actualOldOrdinarySignedNativeField432 N A0.cut (A0.rawNative z) h ∧
      X.V=actualOldOrdinarySignedNativeField432 M cutC V h ∧
      X.Q=actualOldOrdinarySignedNativeField432 M cutC (Qraw z) h:=by
  exact ⟨rfl,rfl,rfl⟩

/-- The physical row-key roster and thresholds are held across
all Used values. Do not reselect by evaluating zero numerical
entries. Actual signed physical anchor conversion is separate. -/
theorem actualOldReverseHeldMovingInputKeys432
    (A0:ActualOrdinaryHeldPhysicalCoordinates N I R)
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (V:Config M.val)(cutC:Paper.Lattice M)
    (Qraw:(A0.used→ℝ)→Config M.val)(cut:ℕ)(z z':A0.used→ℝ)(h:H):
    let X:=actualOldReverseHeldMovingInput432 A0 steps step row v V cutC Qraw cut z h
    let X':=actualOldReverseHeldMovingInput432 A0 steps step row v V cutC Qraw cut z' h
    X.fx=X'.fx ∧ X.fμ=X'.fμ ∧ X.fν=X'.fν ∧ X.bond=X'.bond ∧
      X.cx=X'.cx ∧ X.cμ=X'.cμ ∧ X.cν=X'.cν ∧ X.t=X'.t ∧ X.tc=X'.tc:=by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end Step17Source.Occupied.Marked
