import ActualOldNativeResolvedWickChiral432

/-! Genuine original old resolved nine-bank and numbered physical
assignment. Each nonzero output coefficient has the literal input
three-list Z/4 charge; actual raw spin comes from the old source
coordinate, not a fictitious particle/hole copy of the raw slot. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
 OriginalActualThreeListOpenPairPaths851
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
 XuGap.ActualWickGeneratedBase851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
def actualOldPhysicalInputCharge432 (i:ActualSlots (Slot N.val)):ZMod 4:=
  if actualOldPhysicalInputSide432 actualOldNativeChiralSide432 i then 1 else -1

theorem actualOldNativeResolvedOpenLiveCharge432
    (W:ActualOldResolvedWick432 N M Read)
    (hp:∀i j,actualOldNativeChiralSide432 i=false→∀p:W.Pplus.bank.Path i j,W.Pplus.bank.coef i j p=0)
    (hm:∀i j,actualOldNativeChiralSide432 i=true→∀p:W.Pminus.bank.Path i j,W.Pminus.bank.coef i j p=0)
    (i:ActualSlots (Slot N.val))(o:SignedSlot (Slot M.val))
    (p:(actualOldResolvedOpen432 N M W).bank.Path i o)
    (h:(actualOldResolvedOpen432 N M W).bank.coef i o p≠0):
    actualOldSignedCharge432 o=actualOldPhysicalInputCharge432 i:=by
  have hs:actualOldOutputSide432 o=actualOldPhysicalInputSide432 actualOldNativeChiralSide432 i:=by
    by_contra hn
    exact h (actualOldOpenWrongCoeff432 actualOldNativeChiralSide432
      W.Pplus.bank W.J.bank W.Pc.bank W.Pminus.bank W.P.bank W.Ep.bank W.Eh.bank
      hp hm i o hn p)
  cases o <;> simp [actualOldSignedCharge432,actualOldPhysicalInputCharge432,←hs,actualOldOutputSide432]

theorem actualOldNativeResolvedPairLiveCharge432
    (W:ActualOldResolvedWick432 N M Read)
    (hp:∀i j,actualOldNativeChiralSide432 i=false→∀p:W.Pplus.bank.Path i j,W.Pplus.bank.coef i j p=0)
    (hm:∀i j,actualOldNativeChiralSide432 i=true→∀p:W.Pminus.bank.Path i j,W.Pminus.bank.coef i j p=0)
    (i j:ActualSlots (Slot N.val))
    (p:(actualOldResolvedPair432 N M W).bank.Path i j)
    (h:(actualOldResolvedPair432 N M W).bank.coef i j p≠0):
    actualOldPhysicalInputCharge432 i+actualOldPhysicalInputCharge432 j=0:=by
  have hs:actualOldPhysicalInputSide432 actualOldNativeChiralSide432 i≠
      actualOldPhysicalInputSide432 actualOldNativeChiralSide432 j:=by
    intro he
    exact h (actualOldContinuedWrongCoeff432 actualOldNativeChiralSide432
      W.Pplus.bank W.J.bank W.Pc.bank W.Pminus.bank W.P.bank W.M0.bank W.Mc.bank
      hp hm i j he p)
  cases hi:actualOldPhysicalInputSide432 actualOldNativeChiralSide432 i <;>
    cases hj:actualOldPhysicalInputSide432 actualOldNativeChiralSide432 j <;>
    simp [hi,hj,actualOldPhysicalInputCharge432] at hs ⊢

theorem actualOldNativeSelectedAssignmentCharge432 {n:ℕ}
    (W:ActualOldResolvedWick432 N M Read)
    (hp:∀i j,actualOldNativeChiralSide432 i=false→∀p:W.Pplus.bank.Path i j,W.Pplus.bank.coef i j p=0)
    (hm:∀i j,actualOldNativeChiralSide432 i=true→∀p:W.Pminus.bank.Path i j,W.Pminus.bank.coef i j p=0)
    (key:Fin n↪ActualSlots (Slot N.val))
    [LinearOrder (SignedSlot (Slot M.val))]
    (d:ActualPhysicalAssignment key (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank)
    (h:ℝ)(out:Finset (SignedSlot (Slot M.val)))
    (hn:generatedActualPayload
      (fun i p=>(actualOldResolvedOpen432 N M W).bank.coef (key i) p.1 p.2)
      (fun i j p=>(actualOldResolvedPair432 N M W).bank.coef (key i) (key j) p)
      (fun _ p=>p.1) h out d≠0):
    ∑o∈out,actualOldSignedCharge432 o=
      ((List.finRange n).map (fun i=>actualOldPhysicalInputCharge432 (key i))).sum:=by
  apply actualOldGeneratedPayloadLiveSignedCharge432 actualOldSignedCharge432
    (fun i=>actualOldPhysicalInputCharge432 (key i)) _ _ _ h out d ?_ ?_ hn
  · intro i p h
    exact actualOldNativeResolvedOpenLiveCharge432 W hp hm (key i) p.1 p.2 h
  · intro i j p h
    exact actualOldNativeResolvedPairLiveCharge432 W hp hm (key i) (key j) p h

end
end Step17Source.Occupied.Marked
