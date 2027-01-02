import PhysicalComparison.FaceCount

/-! The fourth power from counting lifts cancels the square of the L⁻² coefficient in the axial comparison. Keep the dependence on the number of blocks in the fixed box. -/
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
variable (U : Config (l*m)) (C : ℝ)
local notation "gain" => (C*((W:ℝ)^4*6))

def term (P : ℕ) (q : Plaquette m) :=
  C / (l:ℝ)^2 * curvature R (root q.1) U P

omit [NeZero l] in
include hl h in
theorem power :
    (C / (l:ℝ)^2)^2 * ((P:ℝ)^4 * 6) ≤ C^2 * ((W:ℝ)^4 * 6) := by
  have a : (0:ℝ) < l := by exact_mod_cast hl
  have b : (P:ℝ) ≤ W*(l:ℝ) := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) b 4) (by norm_num : (0:ℝ) ≤ 6))
    (sq_nonneg _)).trans (le_of_eq ?_)
  field_simp

include h in
theorem single (q : Plaquette m) :
    term R hl U C P q ^ 2 ≤ (C^2 * ((W:ℝ)^4 * 6)) *
      loadAt R hl (fun p => TreeSlice.curvature U p ^ 2) q P := by
  rw [term,mul_pow]
  refine (mul_le_mul_of_nonneg_left (box_square R hl U q) (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (power hl h C) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

include h in
theorem squares :
    ∑ q, term R hl U C P q ^ 2 ≤ gain^2 * ∑ p, TreeSlice.curvature U p ^ 2 := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun q _ => single R hl h U C q)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (overlap R hl h (fun p => TreeSlice.curvature U p ^ 2) (fun _ => sq_nonneg _))
    (by positivity : 0 ≤ C^2 * ((W:ℝ)^4 * 6))).trans (le_of_eq ?_)
  ring

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.term
#print axioms XuGap.PhysicalComparison.power
#print axioms XuGap.PhysicalComparison.single
#print axioms XuGap.PhysicalComparison.squares
