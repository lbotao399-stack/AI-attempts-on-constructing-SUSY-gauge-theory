import ActualOldVisibleBareExteriorTestRead432

/-! Complete literal exterior evaluation of a numbered unprojected bare
test. Expand the finite test vector on every original output occurrence,
then use the original actualCanonicalOpen coefficient exactly once.
No hypothetical determinant magnitude or projection of the completed
output. -/
noncomputable section
open scoped BigOperators
open ReadingFit
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickOrderedRecords851
open XuGap.ActualCanonicalOpenWord851
namespace ActualOldVisiblePhysical432

variable {O : Type*} [Fintype O] [LinearOrder O]

def actualBareTestChoices432 (l : ReadingFit.Word)
    (f : ReadingFit.Atom → O → ℂ) :
    List O → List (ℂ × List (Fin l.length))
  | [] => [(1, [])]
  | o :: w => (Finset.univ : Finset (Fin l.length)).toList.flatMap fun j =>
    (actualBareTestChoices432 l f w).map
      (fun t => (f (l.get j) o * t.1, j :: t.2))

theorem actualBareTestChoices_liveCharge432 (l : ReadingFit.Word)
    (f : ReadingFit.Atom → O → ℂ) (ch : O → ZMod 4)
    (h : ∀ p o, ch o ≠ actualReadingFitAtomCharge432 p → f p o = 0)
    (w : List O) (t : ℂ × List (Fin l.length))
    (ht : t ∈ actualBareTestChoices432 l f w) (hn : t.1 ≠ 0) :
    (w.map ch).sum =
      (t.2.map fun j => actualReadingFitAtomCharge432 (l.get j)).sum := by
  induction w generalizing t with
  | nil =>
      simp [actualBareTestChoices432] at ht
      rw [ht]
      rfl
  | cons o w ih =>
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
      have h1 : f (l.get j) o ≠ 0 := fun hz => hn (by simp [hz])
      have h2 : u.1 ≠ 0 := fun hz => hn (by simp [hz])
      have hq : ch o = actualReadingFitAtomCharge432 (l.get j) := by
        by_contra hq
        exact h1 (h _ _ hq)
      simp [hq,ih u hu h2]

theorem actualBareTestMapOpenProduct432 (l : ReadingFit.Word)
    (f : ReadingFit.Atom → O → ℂ) (w : List O) :
    actualBareTestExterior432 l f (openProduct (signedBasis O) w) =
      ((actualBareTestChoices432 l f w).map fun t =>
        t.1 • openProduct (signedBasis (Fin l.length)) t.2).sum := by
  induction w with
  | nil => simp [actualBareTestChoices432,openProduct]
  | cons o w ih =>
      simp only [openProduct,map_mul,actualBareTestExterior432,
        ExteriorAlgebra.map_apply_ι,signedBasis,actualBareTestLinear_generator432,
        actualBareTestVector432,map_sum] at ih ⊢
      -- Expand every actual target term in the fixed numbered output order.
      rw [ih]
      simp [actualBareTestChoices432,List.sum_flatMap,List.map_flatMap,
        List.map_map, ← Finset.sum_toList, Finset.sum_mul, List.mul_sum,
        smul_mul_assoc,mul_smul_comm,smul_smul]

/-- A nonzero top coefficient of one complete ordered test word must
use each numbered test position exactly once. Original canonical
sorting supplies both the true permutation and all collision zeros. -/
theorem actualBareTopCoefficient_charge432 (l : ReadingFit.Word)
    (f : ReadingFit.Atom → O → ℂ) (ch : O → ZMod 4)
    (h : ∀ p o, ch o ≠ actualReadingFitAtomCharge432 p → f p o = 0)
    (w : List O)
    (hn : actualBareTestRead432 l f (openProduct (signedBasis O) w) ≠ 0) :
    (w.map ch).sum = (l.map actualReadingFitAtomCharge432).sum := by
  classical
  change actualOutputCoefficient Finset.univ
    (actualBareTestExterior432 l f (openProduct (signedBasis O) w)) ≠ 0 at hn
  rw [actualBareTestMapOpenProduct432] at hn
  simp only [map_list_sum,List.map_map,map_smul,smul_eq_mul] at hn
  obtain ⟨t,ht,hLive⟩ : ∃ t ∈ actualBareTestChoices432 l f w,
    t.1 * actualOutputCoefficient Finset.univ
      (openProduct (signedBasis (Fin l.length)) t.2) ≠ 0 := by
    by_contra hNo
    push_neg at hNo
    exact hn (List.sum_eq_zero (by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
      exact hNo t ht))
  have hCoeff : actualOutputCoefficient (Finset.univ : Finset (Fin l.length))
      (openProduct (signedBasis (Fin l.length)) t.2) ≠ 0 :=
    fun hz => hLive (by simp [hz])
  have hScalar : t.1 ≠ 0 := fun hz => hLive (by simp [hz])
  rw [actualCanonicalCoefficient] at hCoeff
  cases hz : actualCanonicalOpen t.2 with
  | none => simp [hz] at hCoeff
  | some a =>
      obtain ⟨c,v⟩ := a
      have hSet : v.toFinset = (Finset.univ : Finset (Fin l.length)) := by
        by_contra he
        exact hCoeff (by simp [hz,he])
      have hData := actualCanonicalOpenData t.2 c v hz
      have hN : v.Nodup := hData.2.2.imp (fun _ _ hlt => ne_of_lt hlt)
      rw [actualBareTestChoices_liveCharge432 l f ch h w t ht hScalar]
      rw [← (hData.2.1.map (fun j => actualReadingFitAtomCharge432 (l.get j))).sum_eq]
      rw [← List.sum_toFinset _ hN, hSet]
      rw [← Fin.sum_univ_ofFn, List.map_ofFn, List.ofFn_getElem]

theorem actualBareBasisRead_charge432 (l : ReadingFit.Word)
    (f : ReadingFit.Atom → O → ℂ) (ch : O → ZMod 4)
    (h : ∀ p o, ch o ≠ actualReadingFitAtomCharge432 p → f p o = 0)
    (o : Finset O) (hn : actualBareTestRead432 l f (actualOutputBasis o) ≠ 0) :
    (∑ i ∈ o, ch i) = (l.map actualReadingFitAtomCharge432).sum := by
  classical
  let w := o.sort (· ≤ ·)
  have hsort : w.Pairwise (· < ·) := by
    exact Finset.sort_sorted_lt _
  have ho : w.toFinset = o := Finset.sort_toFinset _
  have he : actualOutputBasis o = openProduct (signedBasis O) w := by
    rw [← ho,actualSortedOpenBasis w hsort]
  rw [he] at hn
  rw [← ho,List.sum_toFinset ch hsort.nodup]
  exact actualBareTopCoefficient_charge432 l f ch h w hn

end ActualOldVisiblePhysical432
