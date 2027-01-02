import LiteralTree.Paths

/-! The physical edge between the two ordered paths costs one interior term. Neighboring roots need not be distinct on the torus. -/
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

theorem path_edge :
    distance (g (insertAt (lower l) (label J x)) * U (x,i))
      (g (up (insertAt (lower l) (label J x)) i)) ≤ links R b U g := by
  have h := single R b U g (insertAt (lower l) (label J x)) i
  rw [edge,if_pos (JointBox.space _ (open_label x i J)),JointBox.centers,
    JointBox.lower_center,site_label] at h
  exact h

include ht in
theorem via {v : JointBox.Offset} (hv : fits (2*l) v)
    (hc : JointBox.center b v = source l m (advance x i))
    (he : up (insertAt (lower l) (label J x)) i = insertAt hv (label J (advance x i))) :
    distance (U (x,i)) ((g a₁)⁻¹ * g (insertAt hv a₀)) ≤ 3 * links R b U g := by
  have a := flat x τ U b g (lower l) (JointBox.lower_center b) ht
  have c := flat (advance x i) τ U b g hv hc ht
  have m := path_edge x i U g
  rw [he] at m
  rw [← left_iso (g a₁),mul_inv_cancel_left]
  refine (AxialCopies.triangle _ (g (insertAt (lower l) (label J x)) * U (x,i)) _).trans ?_
  rw [right_iso]
  have f := AxialCopies.triangle (g (insertAt (lower l) (label J x)) * U (x,i))
    (g (insertAt hv (label J (advance x i)))) (g (insertAt hv a₀))
  rw [AxialCopies.reverse (g (insertAt hv a₀))] at c
  linarith only [a,c,f,m]

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.path_edge
#print axioms XuGap.LiteralTree.via
