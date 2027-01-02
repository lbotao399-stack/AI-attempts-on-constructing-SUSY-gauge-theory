import ActualOldNativeAffineSignedT0Frame432

/-! Signed complete J-fold connector, retaining the same actual two endpoint
frames and signed physical line. The reversed old positive stored edge
has exactly the inverse connector. This is pointwise on a successful
raw site chart. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
noncomputable section
set_option maxHeartbeats 1500000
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
local notation "T" => actualOldNativeLiteralT0432 step.L step.J hNM order 0
variable (h:ActualOldNativeAffineChannel432)
local notation "E" => actualOldNativeAffineSignedT0Label432 step.L step.J h
local notation "dec" => actualOldNativeT0BondDecode432 step.L step.J

theorem actualOldNativeAffineSignedT0Connector432(U:Config N.val)
    (a a':Site M.val→AA)(y:Site M.val)(i:Fin 4)(d:ActualFirstVariableOffsetChoice step.L step.J)
    (hOdd:step.L%2=1)
    (hFrame:∀z∈({y,advance y i}:Finset (Site M.val)),∀u:I,
      rawSelectedFrame432 G (actualOldNativeAffineSignedField432 U h) a' z u=
        rawSelectedFrame432 G U a (actualOldNativeAffineSignedSite432 h z) (E u)):
    rawConnector432 G (actualOldNativeAffineSignedField432 U h) a' (y,i) (dec d)=
      (if h.2 i then
        rawConnector432 G U a (actualOldNativeAffineSignedStored432 h (y,i))
          (dec (actualOldNativeAffineSignedT0Draw432 step.L step.J h d))
      else
        (rawConnector432 G U a (actualOldNativeAffineSignedStored432 h (y,i))
          (dec (actualOldNativeAffineSignedT0Draw432 step.L step.J h d)))⁻¹):=by
  let b:=dec (actualOldNativeAffineSignedT0Draw432 step.L step.J h d)
  let w:=actualOldNativeAffineSignedSite432 h y
  let u:=actualOldNativeT0Member432 step.L step.J d
  let u':=actualOldNativeT0Member432 step.L step.J (actualOldNativeAffineSignedT0Draw432 step.L step.J h d)
  have hm:u'=E u:=actualOldNativeAffineSignedT0Member432 step.L step.J hOdd h d
  have hb:((G).sampleLeft (y,i) (dec d))=u:=rfl
  have hc:((G).sampleRight (y,i) (dec d))=u:=rfl
  unfold rawConnector432
  rw [hb,hc,hFrame y (by simp),hFrame (advance y i) (by simp),
    actualOldNativeAffineSignedTransportPath432,actualOldNativeAffineSignedT0Site432,
    ←hm,actualOldNativeAffineSignedSiteAdvance432]
  cases hs:h.2 i
  · simp only [hs,Bool.false_eq_true,if_false,actualOldNativeAffineSignedStored432,
      List.map_replicate,actualOldNativeAffineSignedStep432,advance_retreat,Prod.fst,Prod.snd]
    let z:=retreat w (h.1 i)
    have hline:endSigned ((G).site z u') (List.replicate step.L (.inl (h.1 i)))=(G).site w u':=by
      have he:=actualOldNativeSharedRawLineEndpoint432 (hNM:=hNM) T
        (fun (_:Site M.val) (x:AA)=>x) (fun (_:Link M.val) (x:BB)=>x.val)
        (fun _=>dec) δF δQ Cn (z,h.1 i) b
      change endSigned ((G).site z u') _=(G).site (advance z (h.1 i)) u' at he
      simpa [z,advance_retreat] using he
    have hrev:=actualOldNativeSignedReverseTransport432 U ((G).site z u')
      (List.replicate step.L (.inl (h.1 i)))
    rw [hline] at hrev
    have hreverse:∀k:ℕ,reverseGaugeRoute (List.replicate k (.inl (h.1 i)))=
        List.replicate k (.inr (h.1 i)):=by
      intro k
      induction k with
      | zero=>rfl
      | succ k ih=>
        simp only [List.replicate_succ,reverseGaugeRoute,ih,reverseStep]
        rw [←List.replicate_succ',List.replicate_succ]
    rw [hreverse] at hrev
    change rawSelectedFrame432 G U a w u'*
      signedTransport U ((G).site w u') (List.replicate step.L (.inr (h.1 i)))*
        (rawSelectedFrame432 G U a z u')⁻¹=_
    rw [hrev]
    change _=(rawSelectedFrame432 G U a z u'*
      signedTransport U ((G).site z u') (List.replicate step.L (.inl (h.1 i)))*
        (rawSelectedFrame432 G U a w u')⁻¹)⁻¹
    group
  · simp only [hs,if_true,actualOldNativeAffineSignedStored432,List.map_replicate,
      actualOldNativeAffineSignedStep432,Prod.fst,Prod.snd]
    rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0Connector432
