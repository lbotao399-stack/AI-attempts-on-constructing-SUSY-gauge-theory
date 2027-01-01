import B7ActualOldOutputRawUnitSclSelectedPath432
import B7ActualOldNativeEllTail432
import ActualOldOrdinaryRelaxedSelectorPhysicalReads432

/-! Exact native old unit scalar ordered ell-pair read. Full
physical selector queries retained, both integer lifted
ordered columns and their endpoint plaquettes. Not a
numerical coefficient nonzero test or a cut projection.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable (U V:Config n)

theorem actualOldNativeEllFaceGroupReadEq432(p:RegisteredFace n)
    (h:∀e∈actualOldNativeEllFaceRead432 p,U e=V e):
    plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)=
      plaquetteGroup V p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1):=by
  unfold plaquetteGroup
  rw [h _ (by simp [actualOldNativeEllFaceRead432]),h _ (by simp [actualOldNativeEllFaceRead432]),
    h _ (by simp [actualOldNativeEllFaceRead432]),h _ (by simp [actualOldNativeEllFaceRead432])]

theorem actualOldNativeEllSelectorReadEq432(t rsel:ℝ)(p:RegisteredFace n)
    (h:∀e∈(actualOldRelevantSelectorFaces432 t rsel registeredFaceDistance p).biUnion
      actualOldNativeEllFaceRead432,U e=V e):
    actualOldNativeEllKeep432 U t rsel p=actualOldNativeEllKeep432 V t rsel p:=by
  let f:=fun W:Config n=>fun q:RegisteredFace n=>chord
    (plaquetteGroup W q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))
  have hh:∀q∈actualOldRelevantSelectorFaces432 t rsel registeredFaceDistance p,f U q=f V q:=by
    intro q hq
    exact congrArg chord (actualOldNativeEllFaceGroupReadEq432 U V q
      (fun e he=>h e (Finset.mem_biUnion.mpr ⟨q,hq,he⟩)))
  have hU:=actualOldRetainedRelevant_iff432 t rsel registeredFaceDistance (f U)
    (fun _=>actualCompactChordBound _) p
  have hV:=actualOldRetainedRelevant_iff432 t rsel registeredFaceDistance (f V)
    (fun _=>actualCompactChordBound _) p
  unfold actualOldNativeEllKeep432
  cases hu:retained t rsel registeredFaceDistance (f U) p <;>
    cases hv:retained t rsel registeredFaceDistance (f V) p <;> try rfl
  · have h' :=hU.mpr (fun q hq=>(hh q hq).le.trans (hV.mp hv q hq))
    rw [hu] at h'
    contradiction
  · have h' :=hV.mpr (fun q hq=>(hh q hq).ge.trans (hU.mp hu q hq))
    rw [hv] at h'
    contradiction

def actualOldNativeEllColumnRead432(p:RegisteredFace n)(q:ActualOldNativeEllColumn432):
    Finset (Link n):=
  (actualRouteReads p.1 (actualOldNativeEllColumnPath432 q)).toFinset∪
    actualOldNativeEllFaceRead432 (actualOldNativeEllColumnTarget432 p q)

theorem actualOldNativeEllColumnReadEq432(F:FlatSymbol HistTwo HistTwo)
    (p:RegisteredFace n)(q:ActualOldNativeEllColumn432)(a:Fin 3)
    (h:∀e∈actualOldNativeEllColumnRead432 p q,U e=V e):
    actualOldNativeEllColumnValue432 F U p q a=actualOldNativeEllColumnValue432 F V p q a:=by
  let b:=actualOldNativeEllColumnTarget432 p q
  have hG:=actualOldNativeEllFaceGroupReadEq432 U V b
    (fun e he=>h e (Finset.mem_union_right _ he))
  unfold actualOldNativeEllColumnValue432
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro c _
  rw [gaugeTransportEntryActualReads U V p.1 (actualOldNativeEllColumnPath432 q) a c
    (fun e he=>h e (Finset.mem_union_left _ (List.mem_toFinset.mpr he)))]
  change _*curvature (plaquetteGroup U b.1 (orderedFaceAxis b.2 0) (orderedFaceAxis b.2 1)) c=
    _*curvature (plaquetteGroup V b.1 (orderedFaceAxis b.2 0) (orderedFaceAxis b.2 1)) c
  rw [hG]

theorem actualOldNativeEllPairReadEq432(F:FlatSymbol HistTwo HistTwo)
    (t rsel:ℝ)(p:RegisteredFace n)(q r:ActualOldNativeEllColumn432)
    (h:∀e∈actualOldNativeEllPairRead432 t rsel p q r,U e=V e):
    actualOldNativeEllPair432 F U t rsel p q r=actualOldNativeEllPair432 F V t rsel p q r:=by
  have hSel:=actualOldNativeEllSelectorReadEq432 U V t rsel p (fun e he=>h e (by
    simp [actualOldNativeEllPairRead432,he]))
  have hq:∀a,actualOldNativeEllColumnValue432 F U p q a=actualOldNativeEllColumnValue432 F V p q a:=
    fun a=>actualOldNativeEllColumnReadEq432 U V F p q a (fun e he=>h e (by
      simpa [actualOldNativeEllColumnRead432,actualOldNativeEllPairRead432,Finset.mem_union,or_assoc,or_left_comm,or_comm]
        using Or.inl he))
  have hr:∀a,actualOldNativeEllColumnValue432 F U p r a=actualOldNativeEllColumnValue432 F V p r a:=
    fun a=>actualOldNativeEllColumnReadEq432 U V F p r a (fun e he=>h e (by
      simpa [actualOldNativeEllColumnRead432,actualOldNativeEllPairRead432,Finset.mem_union,or_assoc,or_left_comm,or_comm]
        using Or.inr he))
  unfold actualOldNativeEllPair432
  rw [hSel]
  simp_rw [hq,hr]

end
end Step17Source.Occupied.Marked
