import ActualCorrectedSymContourReadShapeJan02

/-! Cross-field read-list specialization of the existing literal symmetric
contour shape. The fields and trial wave may differ, but the original
callbacks and incoming path-read correspondence are fixed. This is
a source-level proof candidate, not a native build receipt. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualOldColorPathLiftIso432
open ActualOldShapePreservesReads432
open scoped BigOperators Matrix
noncomputable section

variable {N M : ℕ+} {Read : Type}

theorem actualOldHistorySymProjectionFieldReadsJan02
    (η K a : ℝ) (hist : List ActualSmoothOccupiedStep)
    (V V' : Paper.GaugeField N) (cut : Paper.Lattice N)
    (r : (Paper.Lattice N × Fin 4) → List Read) (stride : ℕ) :
    ActualOldShapePreservesReads432
      (actualOldHistorySymmetricProjectionIso432 hist V V' cut η K a r r stride) := by
  have hn : ∀h : ActualStationaryHChannel, ActualOldShapePreservesReads432
      (actualOldHistorySignedFullSignSummandIso432 hist V V' cut η K a r r stride h) := by
    intro h
    let t : Paper.Lattice N := 0
    let T : ActualOldColorPathLiftIso432
        (actualOldHistoryBandTransportBank432 hist (actualStationaryHPullField h t V)
          (actualOldSignedPhysicalPulledCut432 h t cut) (r ∘ actualStationaryHPositiveRead h t) stride a)
        (actualOldHistoryBandTransportBank432 hist (actualStationaryHPullField h t V')
          (actualOldSignedPhysicalPulledCut432 h t cut) (r ∘ actualStationaryHPositiveRead h t) stride a) :=
      ⟨fun _ _ => Equiv.refl _, fun _ _ _ => rfl⟩
    let E : ActualOldColorPathLiftIso432
        (actualOldHistoryBandErrorBank432 hist (actualStationaryHPullField h t V)
          (actualOldSignedPhysicalPulledCut432 h t cut) η K (r ∘ actualStationaryHPositiveRead h t) stride a)
        (actualOldHistoryBandErrorBank432 hist (actualStationaryHPullField h t V')
          (actualOldSignedPhysicalPulledCut432 h t cut) η K (r ∘ actualStationaryHPositiveRead h t) stride a) :=
      ⟨fun _ _ => Equiv.refl _, fun _ _ _ => rfl⟩
    have hT : ActualOldShapePreservesReads432 T := by intro i j p; rfl
    have hE : ActualOldShapePreservesReads432 E := by intro i j p; rfl
    exact scale (spinSpatial (mul hT (series (fun n => pow hE n)
      actualBandBinomialCoefficient actualBandBinomialCoefficient)) h t) _ _
  have hA : ActualOldShapePreservesReads432
      (actualOldHistoryAxisFullSignAverageIso432 hist V V' cut η K a r r stride) :=
    fun i j p => hn p.1 i j p.2
  exact scale (add (refl _) (spinRealityAverage
    (scale (add hA (adj hA)) (1/2) (1/2)))) (1/2) (1/2)

variable (hs : List ActualSmoothOccupiedStep) (s : ActualSmoothOccupiedStep)
variable (X X' F F' : Paper.GaugeField N) (U U' : Paper.GaugeField M)
variable (cutF : Paper.Lattice N) (cutC : Paper.Lattice M) (η K a : ℝ)
variable (rX rF : (Paper.Lattice N × Fin 4) → List Read)
variable (rC : (Paper.Lattice M × Fin 4) → List Read)
variable (Gin Gin' : ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG : ActualOldColorPathLiftIso432 Gin Gin')
variable (hg : ActualOldShapePreservesReads432 uG)

theorem actualCorrectedSymContourFieldProductReadsJan02 (z w ζ ξ : ℂ) :
    ActualOldShapePreservesReads432
      (actualCorrectedSymCurrentProductIsoJan02 hs s X X' F F' U U' cutF cutC η K a
        rX rX rF rF rC rC Gin Gin' uG z w ζ ξ) := by
  let S := actualOldHistoryCurrentS432 s X cutF a rX
  let S' := actualOldHistoryCurrentS432 s X' cutF a rX
  let uS : ActualOldColorPathLiftIso432 S S' := ⟨fun _ _ => Equiv.refl _, fun _ _ _ => rfl⟩
  have hs0 : ActualOldShapePreservesReads432 uS := by intro i j p; rfl
  have hAF : ActualOldShapePreservesReads432 (uS.AF z w) := by
    intro i j p
    cases i with
    | inl q => rfl
    | inr q => exact adj hs0 q.val j p
  have hAFs : ActualOldShapePreservesReads432 (uS.AF (star z) (star w)) := by
    intro i j p
    cases i with
    | inl q => rfl
    | inr q => exact adj hs0 q.val j p
  have hAG : ActualOldShapePreservesReads432 (uS.AG z w) := by
    intro i j p
    cases i with
    | inl q => exact hs0 q.val j p
    | inr q => rfl
  have hAGs : ActualOldShapePreservesReads432 (uS.AG (star z) (star w)) := by
    intro i j p
    cases i with
    | inl q => exact hs0 q.val j p
    | inr q => rfl
  have hP := actualOldHistorySymProjectionFieldReadsJan02 η K a hs F F' cutF rF 1
  have hH := actualOldHistorySymProjectionFieldReadsJan02 η K a (hs++[s]) U U' cutC rC s.L
  let hB := add (refl _) (mul (mul (add (refl _) (scale hP (-1) (-1))) hg) hP)
  let Aζ := actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ X cutF rX a
  let Aξ := actualOldHistoryCellCorrectorBank432 (M:=M) hs s ξ X' cutF rX a
  let uA : ActualOldColorPathLiftIso432 Aζ Aξ := ⟨fun _ _ => Equiv.refl _, fun _ _ _ => rfl⟩
  have hA : ActualOldShapePreservesReads432 uA := by intro i j p; rfl
  exact mul (add
    (add (mul (mul (mul hAF hB) hP) (adj (mul hAFs hB)))
      (mul (mul hAG (add (refl _) (scale hH (-1) (-1)))) (adj hAGs)))
    (scale (refl _) (-ζ) (-ξ))) hA

theorem actualCorrectedSymContourFieldResidualReadsJan02 (z w ζ ξ : ℂ) :
    ActualOldShapePreservesReads432
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X' F F' U U' cutF cutC η K a
        rX rX rF rF rC rC Gin Gin' uG z w ζ ξ) := by
  let h := actualCorrectedSymContourFieldProductReadsJan02 hs s X X' F F' U U' cutF cutC η K a
    rX rF rC Gin Gin' uG hg z w ζ ξ
  intro i j p
  unfold actualCorrectedSymCompressionResidualExplicitIsoJan02 actualCompressionGroupedResidual
  rw [h i j p]
  rw [(actualCorrectedSymCurrentProductIsoJan02 hs s X X' F F' U U' cutF cutC η K a
    rX rX rF rF rC rC Gin Gin' uG z w ζ ξ).lift i j p]

theorem actualCorrectedSymContourFieldResolventReadsJan02 (z w ζ ξ : ℂ) :
    ActualOldShapePreservesReads432
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X' F F' U U' cutF cutC η K a
        rX rX rF rF rC rC Gin Gin' uG z w ζ ξ) := by
  let Aζ := actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ X cutF rX a
  let Aξ := actualOldHistoryCellCorrectorBank432 (M:=M) hs s ξ X' cutF rX a
  let uA : ActualOldColorPathLiftIso432 Aζ Aξ := ⟨fun _ _ => Equiv.refl _, fun _ _ _ => rfl⟩
  have hA : ActualOldShapePreservesReads432 uA := by intro i j p; rfl
  have hE := actualCorrectedSymContourFieldResidualReadsJan02 hs s X X' F F' U U' cutF cutC η K a
    rX rF rC Gin Gin' uG hg z w ζ ξ
  exact mul hA (series (fun n => pow hE n) (fun _ => 1) (fun _ => 1))

/-- Exact same trial wave raw/flat specialization used by the current
postGeoPair direct read list. A scale-zero incoming leaf retains all
structural reads. -/
theorem actualCorrectedSymContourPairedFlatReadsJan02 (z : ℂ) :
    ActualOldShapePreservesReads432
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X (fun _ => 1) F (fun _ => 1)
        U (fun _ => 1) cutF cutC η K a rX rX rF rF rC rC
        Gin (Gin.scale 0) ⟨fun _ _ => Equiv.refl _, fun _ _ _ => rfl⟩ z z 0 0) := by
  let e : ActualOldColorPathLiftIso432 Gin (Gin.scale 0) :=
    ⟨fun _ _ => Equiv.refl _, fun _ _ _ => rfl⟩
  have he : ActualOldShapePreservesReads432 e := by intro i j p; rfl
  exact actualCorrectedSymContourFieldResolventReadsJan02 hs s X (fun _ => 1) F (fun _ => 1)
    U (fun _ => 1) cutF cutC η K a rX rF rC Gin (Gin.scale 0) e he z z 0 0

end Step17Source.Occupied.Marked
