import ActualOldHeldPairReadSupport432
import ActualChronologicalPhysicalHeldChart432

/-! Actual old one-grid physical used-coordinate closure for
simultaneous raw U, clipped X and incoming repaired Vs reads.
All active colors of their complete raw physical link union
use ONE actual principal Gaussian marginal; no independently
chosen completions for raw/graph paths. -/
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

/-- Complete numerical physical raw-link closure of given actual
three read rosters. Sraw includes the true raw marked D/Ddot or
density hit support; SX actual SAME-X primitive reads; SV actual
incoming reference P1 reads. Negative repair tests via closure.
Additional selected numerical row/guard support must be supplied
by the actual full physical record in Sraw. -/
def actualOldCompleteRawReadUnion432 {FineCell:Type}
    (F:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n)(Cell:=FineCell))
    (Sraw SX SV:Finset (Link n)):Finset (Link n):=
  Sraw ∪ (SX.biUnion (actualOldColumnRawReads432 F)) ∪
    (SV.biUnion (fun e=>CF.closure (CF.owns e)))

def actualOldUsedCoordinates432
    (w:Windows I (Link n×Fin 3))(S:Finset (Link n)):Finset I:=
  Finset.univ.filter (fun i=>(w.loc i).1∈S)

theorem actualOldUsedCoordinates_mem432
    (w:Windows I (Link n×Fin 3))(S:Finset (Link n))(i:I):
    i∈actualOldUsedCoordinates432 w S↔(w.loc i).1∈S:=by
  simp [actualOldUsedCoordinates432]

/-- All three physical colors, if active, of every retained raw
link are read from this same selected used-coordinate union. If
frozen/inactive the actual held field supplies its original value. -/
theorem actualOldCompleteUsedNativeAgreement432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)
    (S:Finset (Link n))(z:actualOldUsedCoordinates432 w S→ℝ)
    (u v:I→ℝ)(e:Link n)(he:e∈S):
    actualHeldNativeField w A g Ubar UF frozen
      (actualHeldCompletion (actualOldUsedCoordinates432 w S) z u) e=
    actualHeldNativeField w A g Ubar UF frozen
      (actualHeldCompletion (actualOldUsedCoordinates432 w S) z v) e:=by
  apply actualHeldNativeField_used
  intro i hi
  apply (actualOldUsedCoordinates_mem432 w S i).mpr
  rw [hi]
  exact he

/-- Exact same selected covariance and precision on the actual
complete link closure, not a principal block of precision. -/
theorem actualOldCompleteUsedPrecision432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (S:Finset (Link n))(y:ℝ)(hy:0<y)(hC:(w.cov A).PosDef):
    let used:=actualOldUsedCoordinates432 w S
    let C:=(actualUsedCoordinateWindow w used).cov A
    let Q:=actualHeldLocalPrecision w A used y
    C.PosDef ∧ Q.PosDef ∧ (y•Q)*C=1:=
  actualHeldLocalPrecision_supply w A _ y hy hC

variable {FineCell CoarseCell:Type}

/-- One complete original raw read union suffices for simultaneous
raw V, X and P1=Vs numerical values. Coarse U and its actual
instruction/Haar reference record are held common. No local
relaxation of original ξ geometry or ordered net. -/
theorem actualOldCompleteReadAgreement432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)
    (F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n)(Cell:=FineCell))(CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (Sraw SX SV:Finset (Link n))
    (z:actualOldUsedCoordinates432 w (actualOldCompleteRawReadUnion432 F CF Sraw SX SV)→ℝ)
    (u v:I→ℝ)(L:ℕ)(U:Config m)(gf:Site n→SU2)(gc:Site m→SU2)
    (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
    (netF:FineCell→List (Site n→SU2))(netC:CoarseCell→List (Site m→SU2))
    (KF KC:ℕ)(d0:ℝ)(χ:ℝ→ℝ):
    let S:=actualOldCompleteRawReadUnion432 F CF Sraw SX SV
    let used:=actualOldUsedCoordinates432 w S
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
  let used:=actualOldUsedCoordinates432 w S
  let V:=actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion used z u)
  let V':=actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion used z v)
  let Vs:=fun W:Config n=>actualOldScheduledReference432 W gf CF aF RF rankF netF KF
  let Us:=actualOldScheduledReference432 U gc CC aC RC rankC netC KC
  change (∀e∈Sraw,V e=V' e)∧
    (∀e∈SX,repairedFine L Us V (actualAuxiliaryUndoFrame V F) d0 χ e=
      repairedFine L Us V' (actualAuxiliaryUndoFrame V' F) d0 χ e)∧
    (∀e∈SV,Vs V e=Vs V' e)
  have hS:∀e∈S,V e=V' e:=fun e he=>
    actualOldCompleteUsedNativeAgreement432 w A g Ubar UF frozen S z u v e he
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

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldCompleteUsedPrecision432
#print axioms Step17Source.Occupied.Marked.actualOldCompleteReadAgreement432
