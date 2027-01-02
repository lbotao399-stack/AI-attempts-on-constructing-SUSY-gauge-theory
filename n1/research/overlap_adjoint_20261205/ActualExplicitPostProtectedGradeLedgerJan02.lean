import B7ActualOldOccupiedPostOuterArgumentAndGrade432

/-! Original post-role scalar grade marker, BEFORE the existing
D/SL exterior occurrence product. Original post grade is not a
Mayer exp−1. Wave difference is a separate insertion, so the
zero-wave leading grade read has no ambiguity. -/
namespace Step17Source.Occupied.Marked
noncomputable section

inductive ActualExplicitPostBranchJan02
  | protectedShort | failedShort | long | regional
  deriving DecidableEq

structure ActualExplicitPostRadialJan02 where
  zeroWave:ℝ→ℂ
  waveDifference:ℂ
  outer:ℝ

/-- Exact once-profiled original coefficient on the true
protected chart; separate wave insertion retains its own
literal same trial-minus-zero-wave value. -/
def actualExplicitPostProtectedGradeValueJan02
    (R:ActualExplicitPostRadialJan02)(ζ:ℂ):ℂ:=
  actualOldOccupiedPostGradePolynomial432
    (actualOldOccupiedPostShortGrade432 R.zeroWave R.outer) ζ+
      ζ*(R.outer:ℂ)*R.waveDifference

theorem actualExplicitPostProtectedGradeOneJan02
    (R:ActualExplicitPostRadialJan02)
    (hflat:actualOldShortTaylor432 R.zeroWave 0=0):
    actualExplicitPostProtectedGradeValueJan02 R 1=
      (R.outer:ℂ)*(R.zeroWave 1+R.waveDifference):=by
  unfold actualExplicitPostProtectedGradeValueJan02
  rw [actualOldOccupiedPostGradeOne432 _ _ hflat]
  ring

/-- Nonprotected raw terms retain their original whole value,
without pretending to be a third-order Taylor remainder.
Regional is already assigned to its own mandatory seed and
retains the original value. -/
def actualExplicitPostMarkedValueJan02
    (br:ActualExplicitPostBranchJan02)(raw:ℂ)(R:ActualExplicitPostRadialJan02)
    (hard:ℝ)(ζ:ℂ):ℂ:=
  match br with
  | .protectedShort=>actualExplicitPostProtectedGradeValueJan02 R ζ
  | .failedShort=>(hard:ℂ)*raw
  | .long=>(hard:ℂ)*raw
  | .regional=>raw

/-- Actual intact-sector receipts are source-specific:
protected means outer=1 and actual unmasked endpoint plus
wave difference equals literal old full coefficient. Failed
and long only require the actual original hard protector
plateau, not a weak short Taylor hypothesis. -/
theorem actualExplicitPostMarkedValueIntactJan02
    (br:ActualExplicitPostBranchJan02)(raw:ℂ)(R:ActualExplicitPostRadialJan02)(hard:ℝ)
    (hp:br=.protectedShort→actualOldShortTaylor432 R.zeroWave 0=0∧
      R.outer=1∧R.zeroWave 1+R.waveDifference=raw)
    (hh:br=.failedShort∨br=.long→hard=1):
    actualExplicitPostMarkedValueJan02 br raw R hard 1=raw:=by
  cases br with
  | protectedShort=>
    obtain ⟨hflat,hout,hval⟩:=hp rfl
    rw [actualExplicitPostMarkedValueJan02,actualExplicitPostProtectedGradeOneJan02 R hflat,hout,hval]
    simp
  | failedShort=>simp [actualExplicitPostMarkedValueJan02,hh (Or.inl rfl)]
  | long=>simp [actualExplicitPostMarkedValueJan02,hh (Or.inr rfl)]
  | regional=>simp [actualExplicitPostMarkedValueJan02]

end
end Step17Source.Occupied.Marked
