import ActualMeasuredSelectedSignedPlaquetteJan02

/-! Direct actual marked bubble cap for the same selected field.
No smallness imposed on winding occurrences. Source candidate only. -/
namespace Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualPaperSquareChordJan02(U:Paper.GaugeField N)(δ:ℝ)
    (hU:actualPaperWeakChordJan02 U δ)(x:Paper.Lattice N)(a b:Step)
    (hab:stepAxis a≠stepAxis b):
    chord(sourceLink(actualOccupiedPaperTransport U x
      [a,b,reversedStep a,reversedStep b]))≤δ:=by
  cases a with
  | inl i=>
    cases b with
    | inl j=>
      have he:actualOccupiedPaperTransport U x
          [Sum.inl i,Sum.inl j,Sum.inr i,Sum.inr j]=Paper.plaquette U x i j:=by
        simp [actualOccupiedPaperTransport,actualOccupiedPaperEnd,Paper.plaquette,mul_inv_rev,mul_assoc]
        congr 2 <;> abel
      rw [he]
      exact hU _ _ _ hab
    | inr j=>
      let y:=x-Paper.unitStep j
      let d:=U(y,j)
      have he:actualOccupiedPaperTransport U x
          [Sum.inl i,Sum.inr j,Sum.inr i,Sum.inl j]=
          d⁻¹*(Paper.plaquette U y i j)⁻¹*d:=by
        simp only [actualOccupiedPaperTransport,actualOccupiedPaperEnd,Paper.plaquette]
        dsimp [d,y]
        rw [show x+Paper.unitStep i-Paper.unitStep j=x-Paper.unitStep j+Paper.unitStep i by abel]
        rw [show x-Paper.unitStep j+Paper.unitStep i-Paper.unitStep i=x-Paper.unitStep j by abel]
        group
      rw [he,show d⁻¹*(Paper.plaquette U y i j)⁻¹*d=
        d⁻¹*(Paper.plaquette U y i j)⁻¹*(d⁻¹)⁻¹ by simp,
        actualTopPaperChordConjugate432,actualOldPaperChordInverse432]
      exact hU _ _ _ hab
  | inr i=>
    cases b with
    | inl j=>
      let y:=x-Paper.unitStep i
      let a:=U(y,i)
      have he:actualOccupiedPaperTransport U x
          [Sum.inr i,Sum.inl j,Sum.inl i,Sum.inr j]=
          a⁻¹*(Paper.plaquette U y i j)⁻¹*a:=by
        simp only [actualOccupiedPaperTransport,actualOccupiedPaperEnd,Paper.plaquette]
        dsimp [a,y]
        rw [show x-Paper.unitStep i+Paper.unitStep j+Paper.unitStep i-Paper.unitStep j=x by abel]
        group
      rw [he,show a⁻¹*(Paper.plaquette U y i j)⁻¹*a=
        a⁻¹*(Paper.plaquette U y i j)⁻¹*(a⁻¹)⁻¹ by simp,
        actualTopPaperChordConjugate432,actualOldPaperChordInverse432]
      exact hU _ _ _ hab
    | inr j=>
      let y:=x-Paper.unitStep i-Paper.unitStep j
      let A:=U(y,i)*U(y+Paper.unitStep i,j)
      have he:actualOccupiedPaperTransport U x
          [Sum.inr i,Sum.inr j,Sum.inl i,Sum.inl j]=
          A⁻¹*(Paper.plaquette U y i j)*A:=by
        simp only [actualOccupiedPaperTransport,actualOccupiedPaperEnd,Paper.plaquette]
        dsimp [A,y]
        rw [show x-Paper.unitStep i-Paper.unitStep j+Paper.unitStep i=x-Paper.unitStep j by abel]
        group
      rw [he,show A⁻¹*(Paper.plaquette U y i j)*A=
        A⁻¹*(Paper.plaquette U y i j)*(A⁻¹)⁻¹ by simp,
        actualTopPaperChordConjugate432]
      exact hU _ _ _ hab

theorem actualBubbleLoopChordJan02(U:Paper.GaugeField N)(δ:ℝ)
    (hU:actualPaperWeakChordJan02 U δ)(x:Paper.Lattice N)(fuel:ℕ)(w l:List Step)
    (hl:l∈(bubbleLoops fuel w).1):
    chord(sourceLink(actualOccupiedPaperTransport U x l))≤δ:=by
  obtain ⟨p,hne,rfl⟩:=actualBubbleLoopsMemberJan02 fuel w l hl
  rw [actualPaperBubbleTransportJan02,actualTopPaperChordConjugate432]
  exact actualPaperSquareChordJan02 U δ hU _ _ _ hne

theorem actualMarkedLoopBubbleMemberJan02 {k:ℕ}{u:Paper.Lattice N}
    (p:ExplicitMarkKey k u)(q:Fin k)
    (h:(p.2 q).val<(bubbleLoops
      ((actualBasedLinkLoop u (p.1 q)).length*(actualBasedLinkLoop u (p.1 q)).length)
      (actualBasedLinkLoop u (p.1 q))).1.length):
    actualMarkedLoop p q∈(bubbleLoops
      ((actualBasedLinkLoop u (p.1 q)).length*(actualBasedLinkLoop u (p.1 q)).length)
      (actualBasedLinkLoop u (p.1 q))).1:=by
  unfold actualMarkedLoop actualAxialOccurrences
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left h]
  exact List.getElem_mem

/-- Literal selected bubble receipt; δ<1 makes precisely the actual
bubble labels eligible. δ=1 separately uses the genuine all-loop compact
bound. This is not a condition requiring physical torons to be small. -/
theorem actualSharpBubbleBoundFromWeakJan02(U:Paper.GaugeField N)(k:ℕ)(δ:ℝ)
    (hδ:δ<1)(hU:actualPaperWeakChordJan02 U δ):
    actualSharpBubbleBoundJan02 U k δ:=by
  intro i p q e hp
  have hb:(p.2 q).val<(bubbleLoops
      ((actualBasedLinkLoop i.1 (p.1 q)).length*(actualBasedLinkLoop i.1 (p.1 q)).length)
      (actualBasedLinkLoop i.1 (p.1 q))).1.length:=by
    unfold actualMeasuredMarkedPriceJan02 at hp
    split at hp
    · assumption
    · exfalso;linarith
  have hr:=actualBubbleLoopChordJan02 U δ hU i.1
    ((actualBasedLinkLoop i.1 (p.1 q)).length*(actualBasedLinkLoop i.1 (p.1 q)).length)
    (actualBasedLinkLoop i.1 (p.1 q)) (actualMarkedLoop p q)
    (actualMarkedLoopBubbleMemberJan02 p q hb)
  exact (actualPaperCurvatureChordJan02 _ e).trans hr

theorem actualSelectedFinePulledBubbleCapJan02
    (L:ℕ)(cut shift t:Paper.Lattice N)(U:Config N.val)(h:ActualStationaryHChannel)
    (k:ℕ)(δ:ℝ)(hδ:δ<1)(hU:∀x i j,i≠j→chord(plaquetteGroup U x i j)≤δ):
    actualSharpBubbleBoundJan02
      (actualStationaryHPullField h t
        (fun e=>centeredFineOfOriginal N L cut U (e.1+shift,e.2))) k δ:=
  actualSharpBubbleBoundFromWeakJan02 _ k δ hδ
    (actualSelectedFinePulledWeakChordJan02 L cut shift t U h δ hU)

end
end Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
