import ActualNegativeSelectorRadius432
import OriginalActualPhysicalRowPriceBinding851

noncomputable section
namespace ActualNegativeSelectorInput432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851

theorem physicalChord_le_two (U : SU2) : chord U ≤ 2 := by
  have hz : (fundamental U 0 0).re ^ 2 ≤ (1 : ℝ) ^ 2 := by
    nlinarith [physicalUnitNorm U,
      sq_nonneg (fundamental U 0 0).im,
      sq_nonneg (fundamental U 0 1).re,
      sq_nonneg (fundamental U 0 1).im]
  have ha : |(fundamental U 0 0).re| ≤ 1 :=
    abs_le_of_sq_le_sq hz (by norm_num)
  have hb : -1 ≤ (fundamental U 0 0).re := (abs_le.mp ha).1
  have hq : chord U ^ 2 ≤ (2 : ℝ) ^ 2 := by
    linarith [chord_sq U]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hq (by norm_num))

theorem actualRetainedRadius {I : Type} [Fintype I] [DecidableEq I]
    (t r : ℝ) (ht : 0 < t) (hr : 0 < r)
    (d : I → I → ℝ) (U : I → SU2) (p : I) :
    retained t r d (fun q => chord (U q)) p = true ↔
      ∀ q ∈ ActualNegativeSelectorRadius432.query t r d p,
        chord (U q) ≤ t * Real.exp (d p q / r) := by
  rw [retained_iff]
  exact ActualNegativeSelectorRadius432.selector_finset_iff t r ht hr d p
    (fun q => chord (U q)) (fun q => physicalChord_le_two (U q))

variable {n m : ℕ} [NeZero n] [NeZero m]
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C]

theorem actualInputFineMaskRadius
    (X : Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (p : F) (ht : 0 < X.t) (hr : 0 < X.rsel) :
    X.eval.mask p = true ↔
      ∀ q ∈ ActualNegativeSelectorRadius432.query X.t X.rsel X.df p,
        chord (X.fineGroup q) ≤ X.t * Real.exp (X.df p q / X.rsel) := by
  change retained X.t X.rsel X.df (fun q => chord (X.fineGroup q)) p = true ↔ _
  exact actualRetainedRadius X.t X.rsel ht hr X.df X.fineGroup p

theorem actualInputCoarseMaskRadius
    (X : Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (p : C) (ht : 0 < X.tc) (hr : 0 < X.rsel) :
    X.eval.maskc p = true ↔
      ∀ q ∈ ActualNegativeSelectorRadius432.query X.tc X.rsel X.dc p,
        chord (X.coarseGroup q) ≤ X.tc * Real.exp (X.dc p q / X.rsel) := by
  change retained X.tc X.rsel X.dc (fun q => chord (X.coarseGroup q)) p = true ↔ _
  exact actualRetainedRadius X.tc X.rsel ht hr X.dc X.coarseGroup p

theorem actualInputNoiseCompactCap
    (X : Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (b : B) : X.eval.n b ≤ 2 := by
  change chord (X.noiseGroup b) ≤ 2
  exact physicalChord_le_two (X.noiseGroup b)

end ActualNegativeSelectorInput432

#print axioms ActualNegativeSelectorInput432.physicalChord_le_two
#print axioms ActualNegativeSelectorInput432.actualRetainedRadius
#print axioms ActualNegativeSelectorInput432.actualInputFineMaskRadius
#print axioms ActualNegativeSelectorInput432.actualInputCoarseMaskRadius
#print axioms ActualNegativeSelectorInput432.actualInputNoiseCompactCap
