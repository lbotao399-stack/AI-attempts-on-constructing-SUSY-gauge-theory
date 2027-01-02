import ActualOldHistorySymContourReadShape432
import ActualCorrectedSymGraphShapeReadJan02
import ActualRootContourPathReadAgreement432

/-! Corrected split Fsigma and X, same literal original symmetric per-label read and shape algebra. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualOldColorPathLiftIso432
open scoped BigOperators Matrix
noncomputable section
variable {I J K Read:Type}


variable {N M:ℕ+}
open ActualOldShapePreservesReads432
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X Y:Paper.GaugeField N)(U:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rY:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)

/-- Same actual field and read map: signed pulled route
read lists are identically retained at every h/physical
spin label; the shape power recursion acts only on index. -/
theorem actualCorrectedSymContourRawReadsJan02(z ζ ξ:ℂ):
    ActualOldShapePreservesReads432
      (actualCorrectedSymCurrentProductIsoJan02 hs s X X Y Y U U cutF cutC η K a rX rX rY rY rC rC
        Gin Gin (ActualOldColorPathLiftIso432.refl Gin) z z ζ ξ):=by
  let S:=actualOldHistoryCurrentS432 s X cutF a rX
  let uS:ActualOldColorPathLiftIso432 S S:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  have hs0:ActualOldShapePreservesReads432 uS:=by intro i j p;rfl
  have hAF:ActualOldShapePreservesReads432 (uS.AF z z):=by
    intro i j p
    cases i with
    | inl q=>rfl
    | inr q=>exact adj hs0 q.val j p
  have hAFs:ActualOldShapePreservesReads432 (uS.AF (star z) (star z)):=by
    intro i j p
    cases i with
    | inl q=>rfl
    | inr q=>exact adj hs0 q.val j p
  have hAG:ActualOldShapePreservesReads432 (uS.AG z z):=by
    intro i j p
    cases i with
    | inl q=>exact hs0 q.val j p
    | inr q=>rfl
  have hAGs:ActualOldShapePreservesReads432 (uS.AG (star z) (star z)):=by
    intro i j p
    cases i with
    | inl q=>exact hs0 q.val j p
    | inr q=>rfl
  have hP:=actualOldHistorySymProjectionSelfReads432 η K a hs Y cutF rY 1
  have hH:=actualOldHistorySymProjectionSelfReads432 η K a (hs++[s]) U cutC rC s.L
  let hB:=add (refl _) (mul (mul (add (refl _) (scale hP (-1) (-1))) (refl Gin)) hP)
  let Aζ:=actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ X cutF rX a
  let Aξ:=actualOldHistoryCellCorrectorBank432 (M:=M) hs s ξ X cutF rX a
  let uA:ActualOldColorPathLiftIso432 Aζ Aξ:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  have hA:ActualOldShapePreservesReads432 uA:=by intro i j p;rfl
  exact mul (add
    (add (mul (mul (mul hAF hB) hP) (adj (mul hAFs hB)))
      (mul (mul hAG (add (refl _) (scale hH (-1) (-1)))) (adj hAGs)))
    (scale (refl _) (-ζ) (-ξ))) hA

theorem actualCorrectedSymContourResidualReadsJan02(z ζ ξ:ℂ):
    ActualOldShapePreservesReads432
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X Y Y U U cutF cutC η K a
        rX rX rY rY rC rC Gin Gin (ActualOldColorPathLiftIso432.refl Gin) z z ζ ξ):=by
  let h:=actualCorrectedSymContourRawReadsJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ ξ
  intro i j p
  unfold actualCorrectedSymCompressionResidualExplicitIsoJan02 actualCompressionGroupedResidual
  rw [h i j p]
  rw [(actualCorrectedSymCurrentProductIsoJan02 hs s X X Y Y U U cutF cutC η K a
    rX rX rY rY rC rC Gin Gin (ActualOldColorPathLiftIso432.refl Gin) z z ζ ξ).lift i j p]

theorem actualCorrectedSymContourResolventReadsJan02(z ζ ξ:ℂ):
    ActualOldShapePreservesReads432
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X Y Y U U cutF cutC η K a
        rX rX rY rY rC rC Gin Gin (ActualOldColorPathLiftIso432.refl Gin) z z ζ ξ):=by
  let Aζ:=actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ X cutF rX a
  let Aξ:=actualOldHistoryCellCorrectorBank432 (M:=M) hs s ξ X cutF rX a
  let uA:ActualOldColorPathLiftIso432 Aζ Aξ:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  have hA:ActualOldShapePreservesReads432 uA:=by intro i j p;rfl
  have hE:=actualCorrectedSymContourResidualReadsJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ ξ
  exact mul hA (series (fun n=>pow hE n) (fun _=>1) (fun _=>1))

end Step17Source.Occupied.Marked
