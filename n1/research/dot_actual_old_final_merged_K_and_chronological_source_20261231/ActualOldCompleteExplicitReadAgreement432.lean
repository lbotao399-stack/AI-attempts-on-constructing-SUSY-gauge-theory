import B7ActualOldComponentExplicitUsedMarginal432

/-! Actual raw/column/incoming repair read agreement on the SAME
component used marginal that includes EVERY explicit Z operand.
This is the literal old complete read equality proof, not separate
raw-only coordinate completion or a new independent field. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceSchedule851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairedGaugeFrame851
noncomputable section
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]
variable {FineCell CoarseCell:Type}

theorem actualOldCompleteExplicitReadAgreement432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)
    (F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n)(Cell:=FineCell))(CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (Sraw SX SV:Finset (Link n))(Zreads:Finset I)
    (z:actualOldComponentCoordinates432 w (actualOldCompleteRawReadUnion432 F CF Sraw SX SV) Zreads→ℝ)
    (u v:I→ℝ)(L:ℕ)(U:Config m)(gf:Site n→SU2)(gc:Site m→SU2)
    (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
    (netF:FineCell→List (Site n→SU2))(netC:CoarseCell→List (Site m→SU2))
    (KF KC:ℕ)(d0:ℝ)(χ:ℝ→ℝ):
    let S:=actualOldCompleteRawReadUnion432 F CF Sraw SX SV
    let used:=actualOldComponentCoordinates432 w S Zreads
    let V:=actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion used z u)
    let V':=actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion used z v)
    let fineFit:=fun W:Config n=>scheduleFrames CF (gaugeFrame gf W) aF RF rankF netF KF
    let coarseFit:=scheduleFrames CC (gaugeFrame gc U) aC RC rankC netC KC
    let p:=actualHeldNativeRepairPair L V U gf gc CF CC (fineFit V) coarseFit aF aC d0 χ F
    let p':=actualHeldNativeRepairPair L V' U gf gc CF CC (fineFit V') coarseFit aF aC d0 χ F
    (∀e∈Sraw,V e=V' e)∧
    (∀e∈SX,p.Vcolumn e=p'.Vcolumn e)∧
    (∀e∈SV,p.Vstar e=p'.Vstar e):=by
  classical
  let S:=actualOldCompleteRawReadUnion432 F CF Sraw SX SV
  let used:=actualOldComponentCoordinates432 w S Zreads
  let V:=actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion used z u)
  let V':=actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion used z v)
  let Vs:=fun W:Config n=>actualOldScheduledReference432 W gf CF aF RF rankF netF KF
  let Us:=actualOldScheduledReference432 U gc CC aC RC rankC netC KC
  change (∀e∈Sraw,V e=V' e)∧
    (∀e∈SX,repairedFine L Us V (actualAuxiliaryUndoFrame V F) d0 χ e=
      repairedFine L Us V' (actualAuxiliaryUndoFrame V' F) d0 χ e)∧
    (∀e∈SV,Vs V e=Vs V' e)
  have hS:∀e∈S,V e=V' e:=fun e he=>
    actualOldComponentRawAgreement432 w A g Ubar UF frozen S Zreads z u v e he
  refine ⟨?_,?_,?_⟩
  · intro e he
    exact hS e (by unfold S actualOldCompleteRawReadUnion432; exact
      Finset.mem_union_left _ (Finset.mem_union_left _ he))
  · intro e he
    apply actualOldColumnLocal432 L V V' U U gc gc CC aC RC rankC netC KC F d0 χ e
    · intro l hl
      exact hS l (by unfold S actualOldCompleteRawReadUnion432; exact
        Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he,hl⟩)))
    · intro l hl;rfl
    · intro x hx;rfl
  · intro e he
    apply actualOldScheduledReferenceLocal432 V V' gf gf CF aF RF rankF netF KF e
    · intro l hl
      exact hS l (by unfold S actualOldCompleteRawReadUnion432; exact
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he,hl⟩))
    · intro x hx;rfl


/-- The exact explicitly selected smooth Z fields also agree in
THE SAME completion used for raw and repaired path reads. -/
theorem actualOldCompleteExplicitZAgreement432
    (w:Windows I (Link n×Fin 3))(Sraw:Finset (Link n))(Zreads:Finset I)
    (z:actualOldComponentCoordinates432 w Sraw Zreads→ℝ)(u v:I→ℝ)
    (i:I)(hi:i∈Zreads):
    actualHeldCompletion (actualOldComponentCoordinates432 w Sraw Zreads) z u i=
      actualHeldCompletion (actualOldComponentCoordinates432 w Sraw Zreads) z v i:=
  actualHeldCompletion_same _ z u v i (actualOldComponent_Z_mem432 w Sraw Zreads i hi)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldCompleteExplicitReadAgreement432
