import XuGap.PairExtension

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Build a spanning paired frame from projected slot rows
-/

variable {n : ℕ} {P : Op n} {l : List (Test (Slot n))}

theorem extend_containing (p : Quaternionic P) (h : RowFrame P (pairedRows l))
    (x : Test (Slot n)) (i : inSpace P x) :
    ∃ k, RowFrame P (pairedRows k) ∧ rowSpan (pairedRows l) ≤ rowSpan (pairedRows k) ∧
      x ∈ rowSpan (pairedRows k) := by
  obtain ⟨y,iy,hy,sy⟩ := h.residual i
  by_cases a : y = 0
  · rw [a,sub_zero] at sy
    exact ⟨l,h,le_rfl,sy⟩
  obtain ⟨c,hc,t⟩ := unit_scale a
  have j := rowSpan_pair (c • y) l
  refine ⟨_,extend_unit h p (iy.scale c) t (hy.scale c),j,?_⟩
  have b : c • y ∈ rowSpan (pairedRows (c • y :: l)) :=
    row_mem (by simp [pairedRows])
  have d := Submodule.smul_mem _ c⁻¹ b
  rw [inv_smul_smul₀ hc] at d
  simpa only [sub_add_cancel] using Submodule.add_mem _ (j sy) d

theorem in_projected (p : Quaternionic P) (x : Test (Slot n)) :
    inSpace P (x ᵥ* Pᵀ) := by
  rw [inSpace,Matrix.vecMul_vecMul,← Matrix.transpose_mul,p.sq]

theorem projected_slots (p : Quaternionic P) (S : Finset (Slot n)) :
    ∃ l, RowFrame P (pairedRows l) ∧
      ∀ i ∈ S, unitRow i ᵥ* Pᵀ ∈ rowSpan (pairedRows l) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],.nil,by simp⟩
  | insert i S _ ih =>
    obtain ⟨l,t,h⟩ := ih
    obtain ⟨k,q,j,a⟩ := extend_containing p t _ (in_projected p (unitRow i))
    refine ⟨k,q,?_⟩
    intro m hm
    rcases mem_insert.mp hm with rfl|hm
    · exact a
    · exact j (h m hm)

theorem paired_frame (p : Quaternionic P) : ∃ l, PairedFrame P l := by
  obtain ⟨l,h,q⟩ := projected_slots p univ
  refine ⟨l,h,?_⟩
  intro f
  change Pᵀ.vecMulLinear f ∈ _
  rw [← unit_expand f,map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ (f i) (q i (mem_univ _))

#print axioms XuGap.OriginalMeasure.Occupied.extend_containing
#print axioms XuGap.OriginalMeasure.Occupied.in_projected
#print axioms XuGap.OriginalMeasure.Occupied.projected_slots
#print axioms XuGap.OriginalMeasure.Occupied.paired_frame

end XuGap.OriginalMeasure.Occupied
