import LiteralTree.Reduced

/-! Recover distinct physical positive plaquette labels. On boxes of width at most one period the multiplicity factor is one. -/
namespace XuGap.LiteralTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open AxialSupply (lift curvature)
open Step17Source.Occupied.Marked (ActualOldRawPatchFace432)
open PatchGap (Plaquette)
open PhysicalComparison (physical mask)
open scoped Classical
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (P : ℕ)
local notation "Faces" => ActualOldRawPatchFace432 (lift R (p:=P))

def support : Finset (Plaquette n) := Finset.univ.image (physical R (P:=P) b)

theorem size : (support R b P).card ≤ P^4*6 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ]
  exact PhysicalComparison.face_count R

theorem distinct {W : ℕ} (h : P ≤ W*n) (U : Config n) :
    curvature R b U P ≤ (W:ℝ)^4 * ∑ q ∈ support R b P, TreeSlice.curvature U q := by
  let v := mask (support R b P) (TreeSlice.curvature U)
  have t : ∑ q, v q = ∑ q ∈ support R b P, TreeSlice.curvature U q := by simp [v,mask]
  rw [← t]
  refine PhysicalComparison.bound R b h U v ?_ ?_
  · intro q
    unfold v mask
    split
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  · intro f
    exact le_of_eq (if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ f))).symm

theorem once (h : P ≤ n) (U : Config n) :
    curvature R b U P ≤ ∑ q ∈ support R b P, TreeSlice.curvature U q := by
  simpa using distinct R b P (W:=1) (by simpa using h) U

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.support
#print axioms XuGap.LiteralTree.size
#print axioms XuGap.LiteralTree.distinct
#print axioms XuGap.LiteralTree.once
