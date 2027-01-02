import PhysicalComparison.Overlap

/-! Inject the lifted sorted faces into the possible starting vertices and six direction pairs. Use this count before Cauchy–Schwarz. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (torusShift)
open ActualStoredFaceSelectorPrice851 (anchor anchorInjective)
open ActualRepairCompatiblePair851 (fineCenter)
open AxialSupply (Box lift site curvature)
open Step17Source.Occupied.Marked (ActualOldRawPatchFace432)
open PatchGap (Plaquette)
open scoped Classical
variable {l m : ℕ} [NeZero l] [NeZero m] {P W : ℕ} (R : ℕ)
    (hl : 0 < l) (h : P ≤ W*l)
local notation "root" => fineCenter l hl (n:=l*m) rfl
local notation "Faces" => ActualOldRawPatchFace432 (lift R (p:=P))

theorem face_count : Fintype.card Faces ≤ P^4*6 := by
  let f := fun x : Faces => (x.val.1, (⟨x.val.2,x.property.1⟩ : Direction))
  have hf : Function.Injective f := by
    intro x y e
    have hx := congrArg Prod.fst e
    have hd := congrArg (fun z => z.2.val) e
    exact Subtype.ext (Prod.ext hx hd)
  simpa [Box,six] using Fintype.card_le_of_injective f hf

theorem box_square (U : Config (l*m)) (q : Plaquette m) :
    curvature R (root q.1) U P ^ 2 ≤ ((P:ℝ)^4*6) *
      loadAt R hl (fun p => TreeSlice.curvature U p ^ 2) q P := by
  have t : (Fintype.card Faces:ℝ) ≤ (P:ℝ)^4*6 := by exact_mod_cast face_count (P:=P) R
  have a := SignedRows.mean_cap (a:=(P:ℝ)^4*6) (fun _ : Faces => (1:ℝ))
    (fun f => TreeSlice.curvature U (physical R (root q.1) f)) (fun _ => zero_le_one)
    (by simpa using t)
  rw [read]
  simpa only [one_mul,loadAt] using a

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.face_count
#print axioms XuGap.PhysicalComparison.box_square
