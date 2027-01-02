import ActualOldNativeAffineSignedT0BondCost432
/-! Literal spatial signed Q law on the successful original raw chart.
Both site frames are the actual rooted compact minimizers by the exact
signed frame uniqueness theorem. The original true normalized weighted
connector mean alone gives the signed positive/reversed selected Q.
No claim for arbitrary failed-chart tags (not needed on weak local balls). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualPredictorTrueMean851
  XuGap.ActualFrameCompletedProjector851
noncomputable section
set_option maxHeartbeats 1000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "AA" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "BB" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty BB:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:Site M.val→FrameOrder)(δF δQ Cn:ℝ)
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order 0 δF δQ Cn
variable (h:ActualOldNativeAffineChannel432)
local notation "E" => actualOldNativeAffineSignedT0Label432 step.L step.J h

theorem actualOldNativeAffineSignedT0PredictorSuccess432(U:Config N.val)
    (a a':Site M.val→AA)(b b':Link M.val→BB)(hδQ:δQ≤1)
    (y:Site M.val)(i:Fin 4)(hOdd:step.L%2=1)
    (hFrame:∀z∈({y,advance y i}:Finset (Site M.val)),∀u:I,
      rawSelectedFrame432 G (actualOldNativeAffineSignedField432 U h) a' z u=
        rawSelectedFrame432 G U a (actualOldNativeAffineSignedSite432 h z) (E u))
    (hOK:rawBondOK432 G U a (actualOldNativeAffineSignedStored432 h (y,i))):
    rawPredictor432 G (actualOldNativeAffineSignedField432 U h) a' b' hδQ (y,i)=
      actualOldNativeAffineSignedField432 (rawPredictor432 G U a b hδQ) h (y,i):=by
  classical
  let e:=actualOldNativeAffineSignedStored432 h (y,i)
  let Us:=actualOldNativeAffineSignedField432 U h
  let X:=rawConnector432 G U a e
  let X':=rawConnector432 G Us a' (y,i)
  let w:=rawBondWeight432 G e
  let w':=rawBondWeight432 G (y,i)
  let C:=actualOldNativeSignedBondCandidate432 h i
  have cost:∀q,actualObjective X' w' (C q)=actualObjective X w q:=fun q=>
    actualOldNativeAffineSignedT0BondCost432 order δF δQ Cn h U a a' y i hOdd hFrame q
  have hc:Function.Involutive C:=actualOldNativeSignedBondCandidateInv432 h i
  have ho:rawBondOK432 G Us a' (y,i):=by
    obtain ⟨q,hq⟩:=(rawBondOKActualCost432 G U a e hδQ).1 hOK
    apply (rawBondOKActualCost432 G Us a' (y,i) hδQ).2
    exact ⟨C q,by rw [show actualObjective X' w' (C q)=actualObjective X w q from cost q];exact hq⟩
  let hz:=rawBondOKNonzero432 G U a e hδQ hOK
  let hz':=rawBondOKNonzero432 G Us a' (y,i) hδQ ho
  let q:=normalizedGroup (rawBondAverage432 G U a e) hz
  let q':=normalizedGroup (rawBondAverage432 G Us a' (y,i)) hz'
  have h1:=actualUniqueMean X w (rawBondWeightUnit432 G e) hz (C q')
  have h2:=actualUniqueMean X' w' (rawBondWeightUnit432 G (y,i)) hz' (C q)
  have hEq:actualObjective X' w' (C q)=actualObjective X' w' q':=by
    apply le_antisymm
    · rw [cost]
      have hle:=h1.1
      have he:=cost (C q')
      rw [hc] at he
      rw [←he] at hle
      exact hle
    · exact h2.1
  have he:=h2.2 hEq
  have hqphys:rawPredictor432 G U a b hδQ e=q:=by
    unfold rawPredictor432 rawSelectedBond432
    rw [dif_pos hOK] <;> rfl
  have hqs:rawPredictor432 G Us a' b' hδQ (y,i)=q':=by
    unfold rawPredictor432 rawSelectedBond432
    rw [dif_pos ho] <;> rfl
  change rawPredictor432 G Us a' b' hδQ (y,i)=C (rawPredictor432 G U a b hδQ e)
  rw [hqs,hqphys]
  exact he.symm

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0PredictorSuccess432
