import ActualFlagshipBareC3ChildFromMeshes432

/-! Chronological ordinary-only C3: actual zero bare prior then
the literal actual stationary residual and canonical coupled
Laurent lift. Each stage has its own true patch rectangle and
period family. No independent selection of the prior on a
later period. -/
noncomputable section
namespace Step17Source.Occupied.Marked

structure ActualFlagshipBareC3Stage432 where
  step:ActualOrdinaryHistoryStep
  row:ActualOrdinaryRowConstants
  Patch:Type
  patchFinite:Fintype Patch
  patchNonempty:Nonempty Patch
  patchDecidable:DecidableEq Patch
  meshes:ActualOrdinaryCoverMeshFamily432 step Patch

abbrev ActualFlagshipBareC3State432 :=
  List ActualOrdinaryHistoryStep × ActualFlagshipC3LiftedBank432

def actualFlagshipBareC3Initial432:ActualFlagshipBareC3State432:=
  ([],fun _ _ _=>0)

def actualFlagshipBareC3Advance432
    (state:ActualFlagshipBareC3State432)(s:ActualFlagshipBareC3Stage432):
    ActualFlagshipBareC3State432:=
  letI := s.patchFinite
  letI := s.patchNonempty
  letI := s.patchDecidable
  (state.1++[s.step],
    actualFlagshipBareC3ChildLifted432 state.1 s.step s.row s.meshes state.2)

def actualFlagshipBareC3Chronological432
    (stages:List ActualFlagshipBareC3Stage432):ActualFlagshipBareC3State432:=
  stages.foldl actualFlagshipBareC3Advance432 actualFlagshipBareC3Initial432

/-- Literal actual physical prior on an admitted requested period.
Every lifted shift, face, root and H occurrence of the recovered
universal child bank is retained. The previous true numerical
bank is not an independently chosen argument. -/
def actualFlagshipBareC3ChronologicalPrior432 {M:ℕ+}
    (stages:List ActualFlagshipBareC3Stage432):
    ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→ActualOrdinaryClassicalC3Record M:=
  actualClassicalC3NextPrior432 (actualFlagshipBareC3Chronological432 stages).2

theorem actualFlagshipBareC3InitialPriorCoeffZero432 {M:ℕ+}
    (key:ActualClassicalC3CoverKey432 M×ActualStationaryHChannel):
    (actualFlagshipBareC3ChronologicalPrior432 [] key).coeff=0:=by
  simp [actualFlagshipBareC3ChronologicalPrior432,actualFlagshipBareC3Chronological432,
    actualFlagshipBareC3Initial432,actualClassicalC3NextPrior432,
    actualClassicalC3CoverRecord432,actualClassicalC3HRecordBank432,actualClassicalC3HRecord432]

theorem actualFlagshipBareC3ChronologicalHistory432
    (stages:List ActualFlagshipBareC3Stage432):
    (actualFlagshipBareC3Chronological432 stages).1=stages.map ActualFlagshipBareC3Stage432.step:=by
  have h (ss:List ActualFlagshipBareC3Stage432)(state:ActualFlagshipBareC3State432):
      (ss.foldl actualFlagshipBareC3Advance432 state).1=
        state.1++ss.map ActualFlagshipBareC3Stage432.step:=by
    induction ss generalizing state with
    | nil=>simp
    | cons s ss ih=>
      simp only [List.foldl_cons,List.map_cons,ih,actualFlagshipBareC3Advance432]
      simp [List.append_assoc]
  unfold actualFlagshipBareC3Chronological432
  rw [h]
  rfl

end Step17Source.Occupied.Marked
