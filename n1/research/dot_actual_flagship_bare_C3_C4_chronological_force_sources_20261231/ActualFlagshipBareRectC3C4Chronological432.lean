import ActualFlagshipBareRectC3C4Child432

/-! Joint chronological actual ordinary-only prior C3/C4. Each
stage uses the same true ideal stationary rectangle constructor.
The child C3 is constructed first and its exact transported
fourth coefficient is subtracted in the child C4 residual. -/
noncomputable section
namespace Step17Source.Occupied.Marked

structure ActualFlagshipBareRectStage432 where
  step:ActualOrdinaryHistoryStep
  row:ActualOrdinaryRowConstants
  meshes:ActualFlagshipBareRectangleMeshFamily432 step

abbrev ActualFlagshipBareRectHistoryState432:=
  List ActualOrdinaryHistoryStep×ActualFlagshipC3LiftedBank432×ActualFlagshipC4LiftedBank432

def actualFlagshipBareRectInitial432:ActualFlagshipBareRectHistoryState432:=
  ([],(fun _ _ _=>0),(fun _ _ _=>0))

def actualFlagshipBareRectAdvance432
    (s:ActualFlagshipBareRectHistoryState432)(j:ActualFlagshipBareRectStage432):
    ActualFlagshipBareRectHistoryState432:=
  let new3:=actualFlagshipBareRectChildC3Lifted432 s.1 j.step j.row j.meshes s.2.1
  let new4:=actualFlagshipBareRectChildC4Lifted432 s.1 j.step j.row j.meshes
    s.2.1 s.2.2 new3
  (s.1++[j.step],new3,new4)

def actualFlagshipBareRectChronological432
    (stages:List ActualFlagshipBareRectStage432):ActualFlagshipBareRectHistoryState432:=
  stages.foldl actualFlagshipBareRectAdvance432 actualFlagshipBareRectInitial432

def actualFlagshipBareRectPrior3_432 {M:ℕ+}
    (stages:List ActualFlagshipBareRectStage432):
    ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→ActualOrdinaryClassicalC3Record M:=
  actualClassicalC3NextPrior432 (actualFlagshipBareRectChronological432 stages).2.1

def actualFlagshipBareRectPrior4_432 {M:ℕ+}
    (stages:List ActualFlagshipBareRectStage432):
    ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→ActualOrdinaryClassicalC4Record M:=
  actualClassicalC4NextPrior432 (actualFlagshipBareRectChronological432 stages).2.2

theorem actualFlagshipBareRectChronologicalHistory432
    (stages:List ActualFlagshipBareRectStage432):
    (actualFlagshipBareRectChronological432 stages).1=
      stages.map ActualFlagshipBareRectStage432.step:=by
  have h (ss:List ActualFlagshipBareRectStage432)(s:ActualFlagshipBareRectHistoryState432):
      (ss.foldl actualFlagshipBareRectAdvance432 s).1=s.1++ss.map ActualFlagshipBareRectStage432.step:=by
    induction ss generalizing s with
    | nil=>simp
    | cons j ss ih=>
      simp only [List.foldl_cons,List.map_cons,ih,actualFlagshipBareRectAdvance432]
      simp [List.append_assoc]
  unfold actualFlagshipBareRectChronological432
  rw [h]
  rfl

theorem actualFlagshipBareRectPrior3InitialCoeff432 {M:ℕ+}
    (p:ActualClassicalC3CoverKey432 M×ActualStationaryHChannel):
    (actualFlagshipBareRectPrior3_432 [] p).coeff=0:=by
  simp [actualFlagshipBareRectPrior3_432,actualFlagshipBareRectChronological432,
    actualFlagshipBareRectInitial432,actualClassicalC3NextPrior432,
    actualClassicalC3CoverRecord432,actualClassicalC3HRecordBank432,actualClassicalC3HRecord432]

theorem actualFlagshipBareRectPrior4InitialCoeff432 {M:ℕ+}
    (p:ActualClassicalC4CoverKey432 M×ActualStationaryHChannel):
    (actualFlagshipBareRectPrior4_432 [] p).coeff=0:=by
  simp [actualFlagshipBareRectPrior4_432,actualFlagshipBareRectChronological432,
    actualFlagshipBareRectInitial432,actualClassicalC4NextPrior432,
    actualClassicalC4CoverRecord432,actualClassicalC4HRecordBank432,actualClassicalC4HRecord432]

end Step17Source.Occupied.Marked
