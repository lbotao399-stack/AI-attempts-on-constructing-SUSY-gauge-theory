import PhysicalComparison.Support

/-! Pull back a set of coarse plaquettes to exactly the fine plaquette labels read by its fitted boxes. The size estimate counts the distinct labels once. -/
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
variable (s : Finset (Plaquette m))

def previous (P : ℕ) :=
  s.biUnion (fun q => Finset.univ.image (physical R (P:=P) (root q.1)))

theorem previous_count : (previous R hl s P).card ≤ s.card * (P^4 * 6) := by
  refine Finset.card_biUnion_le.trans ?_
  apply le_trans (b := ∑ _q ∈ s, P^4 * 6)
  · refine Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    exact face_count R
  simp

theorem restricted (v : Plaquette (l*m) → ℝ) {q : Plaquette m}
    (hq : q ∈ s) :
    loadAt R hl (mask (previous R hl s P) v) q P = loadAt R hl v q P := by
  refine Finset.sum_congr rfl fun f _ => if_pos (Finset.mem_biUnion.mpr ⟨q,hq,?_⟩)
  exact Finset.mem_image_of_mem _ (Finset.mem_univ f)

include h in
theorem local_overlap (v : Plaquette (l*m) → ℝ) (hv : ∀ p, 0 ≤ v p) :
    ∑ q ∈ s, loadAt R hl v q P ≤ ((W:ℝ)^4*6) * ∑ p ∈ previous R hl s P, v p := by
  let w := mask (previous R hl s P) v
  have nn (i) : 0 ≤ w i := by unfold w mask; split; exact hv _; exact le_rfl
  have a := overlap R hl h w nn
  have t : ∑ i, w i = ∑ i ∈ previous R hl s P, v i := by
    simp [w,mask]
  rw [t] at a
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_univ_sum_of_nonneg (s:=s)
    (f:=fun q => loadAt R hl w q P) (fun _ => Finset.sum_nonneg fun _ _ => nn _)).trans a)
  exact Finset.sum_congr rfl fun _ hq => (restricted R hl s v hq).symm

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.previous
#print axioms XuGap.PhysicalComparison.previous_count
#print axioms XuGap.PhysicalComparison.restricted
#print axioms XuGap.PhysicalComparison.local_overlap
