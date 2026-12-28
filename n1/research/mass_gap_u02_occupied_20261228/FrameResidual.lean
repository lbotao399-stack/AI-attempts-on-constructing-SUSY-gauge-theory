import XuGap.PairFrame

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Orthogonal residuals by finite subtraction
-/

variable {n : ℕ} {P : Op n} {u v : Test (Slot n)} {l : List (Test (Slot n))}

theorem row_mem (h : u ∈ l) : u ∈ rowSpan l := Submodule.subset_span h

theorem rowSpan_cons (v : Test (Slot n)) (l : List (Test (Slot n))) :
    rowSpan l ≤ rowSpan (v::l) :=
  Submodule.span_mono fun _ h => List.mem_cons_of_mem v h

theorem rowSpan_pair (v : Test (Slot n)) (l : List (Test (Slot n))) :
    rowSpan (pairedRows l) ≤ rowSpan (pairedRows (v::l)) :=
  (rowSpan_cons _ _).trans (rowSpan_cons _ _)

theorem Away.scale (h : Away u l) (c : ℂ) : Away (c • u) l := by
  intro y hy
  rw [rowMetric_smul,h y hy,mul_zero]

theorem Away.sub (h : Away u l) (g : Away v l) : Away (u-v) l := by
  intro y hy
  rw [rowMetric_sub,h y hy,g y hy,sub_zero]

theorem RowFrame.residual (h : RowFrame P l) {x : Test (Slot n)} (hx : inSpace P x) :
    ∃ y, inSpace P y ∧ Away y l ∧ x-y ∈ rowSpan l := by
  induction h with
  | nil =>
    exact ⟨x,hx,fun v hv => (List.not_mem_nil hv).elim,by rw [sub_self]; exact Submodule.zero_mem _⟩
  | @cons u l iu su hu _ ih =>
    obtain ⟨y,iy,hy,sy⟩ := ih
    let c := rowMetric y u
    refine ⟨y-c • u,iy.sub (iu.scale c),?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · rw [rowMetric_sub,rowMetric_smul,su,mul_one]
        exact sub_self _
      · exact (hy.sub (hu.scale c)) z hz
    · rw [show x-(y-c • u) = (x-y)+c • u by abel]
      exact Submodule.add_mem _ (rowSpan_cons u l sy)
        (Submodule.smul_mem _ c (row_mem List.mem_cons_self))

#print axioms XuGap.OriginalMeasure.Occupied.row_mem
#print axioms XuGap.OriginalMeasure.Occupied.rowSpan_cons
#print axioms XuGap.OriginalMeasure.Occupied.rowSpan_pair
#print axioms XuGap.OriginalMeasure.Occupied.Away.scale
#print axioms XuGap.OriginalMeasure.Occupied.Away.sub
#print axioms XuGap.OriginalMeasure.Occupied.RowFrame.residual

end XuGap.OriginalMeasure.Occupied
