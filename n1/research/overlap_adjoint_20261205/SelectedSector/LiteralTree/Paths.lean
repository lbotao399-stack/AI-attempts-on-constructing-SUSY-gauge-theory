import LiteralTree.Join

/-! The same lifted sweep follows the chosen tree on the nose. The ordered word reads precisely its physical root frame. -/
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
variable (τ : Site m → FrameOrder) (U : Config (l*m)) (b : Site (l*m))
    (g : Box (2*actualOldNativeT0Radius432 l J+1+2*l) → SU2)
    {v : JointBox.Offset} (hv : fits (2*l) v)
    (hc : JointBox.center b v = source l m x)
    (ht : ∀ e ∈ TreePaths.edges τ l, U e = 1)

include hc in
theorem word :
    PatchPaths.word R b U (τ y) (insertAt hv a₀) (insertAt hv (label J x)) =
      TreePaths.frame τ U x := by
  have hr : lift R a₀ = 0 := actualOldNativeT0RootLift432 _ _
  have hs : site R b (insertAt hv a₀) = source l m x := by
    rw [JointBox.centers,hc,site,hr]
    rfl
  rw [PatchPaths.word,hs,delta,delta,add_sub_add_right_eq_sub,hr,sub_zero,shift_label,
    order,transport]
  rfl

include hc in
theorem path :
    distance (g (insertAt hv a₀) * TreePaths.frame τ U x) (g (insertAt hv (label J x))) ≤
      links R b U g := by
  rw [← word x τ U b hv hc]
  exact sweep R b U g (τ y) _ _

include ht hc in
theorem flat :
    distance (g (insertAt hv a₀)) (g (insertAt hv (label J x))) ≤ links R b U g := by
  have e : TreePaths.frame τ U x = 1 :=
    TreeSlice.flat (fun f hf => ht f ((TreePaths.used τ).mpr ⟨x,hf⟩))
  simpa only [e,mul_one] using path x τ U b g hv hc

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.word
#print axioms XuGap.LiteralTree.path
#print axioms XuGap.LiteralTree.flat
