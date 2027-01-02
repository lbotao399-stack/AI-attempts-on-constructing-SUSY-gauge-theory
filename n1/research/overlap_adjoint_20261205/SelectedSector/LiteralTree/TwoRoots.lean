import LiteralTree.Middle

/-! A crossing uses its positive coarse step in the lift. For a link inside a cell the two roots coincide exactly. -/
namespace XuGap.LiteralTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualNativeLocalGapRow851
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open Step17Source.Occupied.HardTwo (FrameOrder actualOrderedLiftRoute)
open AxialSupply (Box room up site lift)
open AxialCopies (distance relative left_iso right_iso)
open PatchPaths (edge links edge_nonneg)
open scoped Classical
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (cell center shift source root crosses)
open JointBox (insertAt lower side fits)
open Step17Source.Occupied.HardTwo
variable {l m J : ℕ} [NeZero l] [NeZero m]
    (x : Site (l*m)) (i : Fin 4)
local notation "o" => center l
local notation "u" => Guarded.offset l m (center l)
local notation "R" => actualOldNativeT0Radius432 l J
local notation "p" => (2*R+1:ℕ)
local notation "P" => (p+2*l)
local notation "a₀" => actualOldNativeT0Root432 l J
local notation "y" => cell l m (AxialCopies.center l) x
variable (τ : Site m → FrameOrder) (U : Config (l*m))
    (g : Box (2*actualOldNativeT0Radius432 l J+1+2*l) → SU2)
    (ht : ∀ e ∈ TreePaths.edges τ l, U e = 1)
local notation "b" => source l m x
local notation "a₁" => insertAt (lower l) a₀
local notation "a₂" => insertAt (side l i) a₀

include ht in
theorem internal (h : ¬crosses l m o x i) :
    distance (U (x,i)) 1 ≤ 3 * links R b U g := by
  have e : JointBox.center b JointBox.origin = source l m (advance x i) := by
    rw [JointBox.lower_center,source,source,AxialCopies.cell_advance,if_neg h]
  simpa only [inv_mul_cancel] using via x i τ U g ht (lower l) e (inside x i h)

include ht in
theorem crossing (h : crosses l m o x i) :
    distance (U (x,i)) ((g a₁)⁻¹ * g a₂) ≤ 3 * links R b U g := by
  refine via x i τ U g ht (side l i) ?_ (across x i h)
  have hl := Nat.pos_of_ne_zero (NeZero.ne l)
  rw [show source l m (advance x i) = root l (advance y i) by
        rw [source,AxialCopies.cell_advance,if_pos h],
      ← LiteralPatch.centers hl]
  apply JointBox.shifted b hl rfl _ i
  rw [JointBox.lower_center,LiteralPatch.centers]
  rfl

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.internal
#print axioms XuGap.LiteralTree.crossing
