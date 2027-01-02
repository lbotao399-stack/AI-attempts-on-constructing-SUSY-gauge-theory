import ActualOriginalMaskedVariableWickJan02

/-! Exact original read closure at the level of a held physical link.
All assignment choices and the common forest are fixed in the local
chart. Repair dependencies, in particular negative reads, stay in
the supplied actual original repair decoder. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
open XuGap.ActualOriginalMaskFrozenCommonFineJan02
open XuGap.ActualNativeCanonicalLiftPath851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo

variable {Read:Type}{agree:Read→Prop}(N M:ℕ+)
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩

def rawColumnRead (L:ℕ)(F:CommonForest N.val)
    (raw:Link N.val→List Read)(coarse:Link M.val→List Read)(e:Link N.val):List Read :=
  (completeFineRead F e).toList.flatMap raw ++
  (replicaRead (m:=M.val) L e).toList.flatMap coarse

theorem actualCorrectedFineReadAgreement (L:ℕ)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (U U' V V':Config N.val)(W W':Config M.val)
    (raw repaired assignment:Link N.val→List Read)(coarse:Link M.val→List Read)
    (hr:∀l,(∀b∈raw l,agree b)→U l=U' l)
    (hv:∀l,(∀b∈repaired l,agree b)→V l=V' l)
    (hc:∀l,(∀b∈coarse l,agree b)→W l=W' l)
    (e:Link N.val)
    (h:∀b∈correctedFineRead N M L assigned F raw repaired assignment coarse e,agree b):
    maskFrozenFine L W U V assigned F d0 χ e=
    maskFrozenFine L W' U' V' assigned F d0 χ e := by
  apply maskFrozen_link_read_eq L W W' U U' V V' assigned F d0 χ e
  · intro l hl
    apply hr
    intro b hb
    apply h b
    unfold correctedFineRead
    apply List.mem_append.mpr
    left
    exact List.mem_flatMap.mpr ⟨l,by simpa using hl,by simp [hb]⟩
  · intro l hl ha
    apply hv
    intro b hb
    apply h b
    unfold correctedFineRead
    apply List.mem_append.mpr
    left
    exact List.mem_flatMap.mpr ⟨l,by simpa using hl,by simp [ha,hb]⟩
  · apply replica_read_eq
    intro l hl
    apply hc
    intro b hb
    apply h b
    unfold correctedFineRead
    exact List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨l,by simpa using hl,hb⟩))

/-- Exact raw column query closure on the symbolic empty-assignment
branch. No repaired fine value or selector is queried. -/
theorem actualRawColumnReadAgreement (L:ℕ)(F:CommonForest N.val)
    (d0:ℝ)(χ:ℝ→ℝ)(U U':Config N.val)(W W':Config M.val)
    (raw:Link N.val→List Read)(coarse:Link M.val→List Read)
    (hr:∀l,(∀b∈raw l,agree b)→U l=U' l)
    (hc:∀l,(∀b∈coarse l,agree b)→W l=W' l)
    (e:Link N.val)(h:∀b∈rawColumnRead N M L F raw coarse e,agree b):
    rawColumn L W U F d0 χ e=rawColumn L W' U' F d0 χ e := by
  rw [←maskFrozen_seedFree L W U U F d0 χ,
    ←maskFrozen_seedFree L W' U' U' F d0 χ]
  apply actualCorrectedFineReadAgreement N M L ∅ F d0 χ
    U U' U U' W W' raw raw (fun _=>[]) coarse hr hr hc e
  simpa [correctedFineRead,rawColumnRead] using h

/-- A single fixed centered reindex pulls back both numerical field
and stored-link read list. Thus the original field-level equality
gives the exact Paper path input equality on each held query. -/
theorem actualCenteredFineReadAgreement (L:ℕ)(cut:Paper.Lattice N)
    (U U':Config N.val)(reads:Link N.val→List Read)
    (h:∀e,(∀b∈reads e,agree b)→U e=U' e)
    (e:Paper.Lattice N×Fin 4)
    (he:∀b∈fineReadOfOriginal N L cut reads e,agree b):
    centeredFineOfOriginal N L cut U e=
      centeredFineOfOriginal N L cut U' e := by
  unfold centeredFineOfOriginal actualCenteredFineField paperConfig
  apply congrArg paperLink
  apply h
  exact he

theorem actualCenteredCoarseReadAgreement (cut:Paper.Lattice M)
    (U U':Config M.val)(reads:Link M.val→List Read)
    (h:∀e,(∀b∈reads e,agree b)→U e=U' e)
    (e:Paper.Lattice M×Fin 4)
    (he:∀b∈coarseReadOfOriginal M cut reads e,agree b):
    centeredCoarseOfOriginal M cut U e=
      centeredCoarseOfOriginal M cut U' e := by
  unfold centeredCoarseOfOriginal actualCenteredCoarseField paperConfig
  apply congrArg paperLink
  apply h
  exact he


/-- The original raw-column registry may already include more
reads (e.g. owner tokens). Use its literal superset instead of
replacing the old list. -/
theorem actualRawColumnOriginalReadAgreement (L:ℕ)(F:CommonForest N.val)
    (d0:ℝ)(χ:ℝ→ℝ)(U U':Config N.val)(W W':Config M.val)
    (raw:Link N.val→List Read)(coarse:Link M.val→List Read)
    (colRead:Link N.val→List Read)
    (hsub:∀e b,b∈rawColumnRead N M L F raw coarse e→b∈colRead e)
    (hr:∀l,(∀b∈raw l,agree b)→U l=U' l)
    (hc:∀l,(∀b∈coarse l,agree b)→W l=W' l)
    (e:Link N.val)(h:∀b∈colRead e,agree b):
    rawColumn L W U F d0 χ e=rawColumn L W' U' F d0 χ e :=
  actualRawColumnReadAgreement N M L F d0 χ U U' W W' raw coarse hr hc e
    (fun b hb=>h b (hsub e b hb))

/-- All four actual centered field decoders on the held mask
chart. The separately stored incoming repaired field is not
inferred equal to the compatible Fsigma field. -/
structure actualMaskedFieldAgreement
    (L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (assigned:Finset (Link N.val))(F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (U U' V V':Config N.val)(W W':Config M.val)
    (raw repaired assignment colRead incomingRead:Link N.val→List Read)
    (coarse:Link M.val→List Read) : Prop where
  compatible:∀e,(∀b∈fineReadOfOriginal N L cutF
      (correctedFineRead N M L assigned F raw repaired assignment coarse) e,agree b)→
    centeredFineOfOriginal N L cutF (maskFrozenFine L W U V assigned F d0 χ) e=
      centeredFineOfOriginal N L cutF (maskFrozenFine L W' U' V' assigned F d0 χ) e
  column:∀e,(∀b∈fineReadOfOriginal N L cutF colRead e,agree b)→
    centeredFineOfOriginal N L cutF (rawColumn L W U F d0 χ) e=
      centeredFineOfOriginal N L cutF (rawColumn L W' U' F d0 χ) e
  incoming:∀e,(∀b∈fineReadOfOriginal N L cutF incomingRead e,agree b)→
    centeredFineOfOriginal N L cutF V e=centeredFineOfOriginal N L cutF V' e
  coarse:∀e,(∀b∈coarseReadOfOriginal M cutC coarse e,agree b)→
    centeredCoarseOfOriginal M cutC W e=centeredCoarseOfOriginal M cutC W' e

def actualMaskedFieldAgreement_of_original_reads
    (L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (assigned:Finset (Link N.val))(F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (U U' V V':Config N.val)(W W':Config M.val)
    (raw repaired assignment colRead incomingRead:Link N.val→List Read)
    (coarse:Link M.val→List Read)
    (hsub:∀e b,b∈rawColumnRead N M L F raw coarse e→b∈colRead e)
    (hr:∀l,(∀b∈raw l,agree b)→U l=U' l)
    (hv:∀l,(∀b∈repaired l,agree b)→V l=V' l)
    (hi:∀l,(∀b∈incomingRead l,agree b)→V l=V' l)
    (hc:∀l,(∀b∈coarse l,agree b)→W l=W' l):
    actualMaskedFieldAgreement (agree:=agree) N M L cutF cutC assigned F d0 χ
      U U' V V' W W' raw repaired assignment colRead incomingRead coarse :=
  ⟨actualCenteredFineReadAgreement N L cutF _ _ _
      (actualCorrectedFineReadAgreement N M L assigned F d0 χ
        U U' V V' W W' raw repaired assignment coarse hr hv hc),
    actualCenteredFineReadAgreement N L cutF _ _ _
      (actualRawColumnOriginalReadAgreement N M L F d0 χ U U' W W'
        raw coarse colRead hsub hr hc),
    actualCenteredFineReadAgreement N L cutF V V' incomingRead hi,
    actualCenteredCoarseReadAgreement M cutC W W' coarse hc⟩

end Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02
end
#print axioms Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02.actualCorrectedFineReadAgreement
#print axioms Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02.actualRawColumnReadAgreement
#print axioms Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02.actualCenteredFineReadAgreement
#print axioms Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02.actualCenteredCoarseReadAgreement

#print axioms Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02.actualMaskedFieldAgreement_of_original_reads
