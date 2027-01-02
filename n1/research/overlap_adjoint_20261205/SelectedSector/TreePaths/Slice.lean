import TreePaths.Condition

/-! Joint distribution of tree links and transformed non-tree links under the original SU(2) input measure. The first marginal keeps every selected link, the second has the product slice law. -/
namespace XuGap.TreePaths
noncomputable section
open scoped BigOperators

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
open ActualNativeFaceSelectorBall851 (Index)
open List
variable {i j : Fin 4} {v w : Index} {a : List (Fin 4)} {p q : List Step}
open ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (torusShift)
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (source center cell root shift)
variable {l m : ℕ} [NeZero l] [NeZero m]
    {x y : Site (l*m)} {z : Site m} (σ : Site m → Equiv.Perm (Fin 4))
open ActualNativeLocalGapRow851 (pathReads stepRead)
variable {e : Link (l*m)} {s : Step}
open PatchGap (gauge)
open TreeSlice (travel)
variable (U : Config (l*m)) {V : Config (l*m)} (odd : l = 2*(l/2)+1)
open MeasureTheory
open scoped ENNReal

def readback : retained (edges σ l) → SU2 := fun e => reduced σ U e.val

theorem pair :
    ((separate (edges σ l) U).1,readback σ U) =
      ((separate (edges σ l) U).1,
        rotateAt σ l (separate (edges σ l) U).1 (separate (edges σ l) U).2) := by
  have a := selected σ (separate (edges σ l) U).1 (separate (edges σ l) U).2
  rw [fill_split] at a
  unfold rotateAt
  rw [← a]
  rfl

theorem law (l : ℕ) [NeZero l] : MeasurePreserving
    (fun U : Config (l*m) => ((separate (edges σ l) U).1,readback σ U))
    (linkMeasure (l*m)) ((haar (edges σ l)).prod (haar (retained (edges σ l)))) := by
  haveI := probability (edges σ l)
  haveI := probability (retained (edges σ l))
  have a := (MeasurePreserving.id (haar (edges σ l))).skew_product (joint σ l)
    (Filter.Eventually.of_forall fun t => (conditional σ t).map_eq)
  simp_rw [pair σ]
  exact a.comp (split (edges σ l))

theorem marginal (l : ℕ) [NeZero l] : MeasurePreserving
    (fun U : Config (l*m) => readback σ U) (linkMeasure (l*m)) (haar (retained (edges σ l))) := by
  haveI := probability (edges σ l)
  haveI := probability (retained (edges σ l))
  exact measurePreserving_snd.comp (law σ l)

include odd in
theorem reconstruct : slice (edges σ l) (readback σ U) = reduced σ U := by
  funext e
  by_cases he : e ∈ edges σ l
  · simp only [slice,fill,dif_pos he,Pi.one_apply]
    exact (tree_one σ U odd he).symm
  simp [slice,fill,he,readback]

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.readback
#print axioms XuGap.TreePaths.pair
#print axioms XuGap.TreePaths.law
#print axioms XuGap.TreePaths.marginal
#print axioms XuGap.TreePaths.reconstruct
