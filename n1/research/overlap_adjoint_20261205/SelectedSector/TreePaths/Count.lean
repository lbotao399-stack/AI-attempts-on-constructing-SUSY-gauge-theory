import TreePaths.Vertex

/-! One eliminated link per nonroot vertex. The calculation includes one-site coarse tori and the empty tree at block length one. -/
namespace XuGap.TreePaths
noncomputable section
open scoped BigOperators

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
open ActualNativeFaceSelectorBall851 (Index)
open List
variable {i j : Fin 4} {v w : Index} {a : List (Fin 4)} {p q : List Step}
open ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (torusShift)
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (source center cell root shift)
variable {l m : ℕ} [NeZero l] [NeZero m]
    {x y : Site (l*m)} {z : Site m} (σ : Site m → Equiv.Perm (Fin 4))
open ActualNativeLocalGapRow851 (pathReads stepRead)
variable {e : Link (l*m)} {s : Step}
open PatchGap (gauge)
open TreeSlice (travel)
variable (U : Config (l*m)) {V : Config (l*m)} (odd : l = 2*(l/2)+1)

include odd in
theorem vertices :
    (edges σ l).card = (Finset.univ \ roots l m).card := by
  apply Finset.card_bij (fun e _ => child σ e)
  · exact fun e he => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,not_root σ odd he⟩
  · intro e he d hd eq
    exact sole σ (later σ odd he) (by rw [eq]; exact later σ odd hd)
  · intro x hx
    obtain ⟨e,h⟩ := has_parent σ (Finset.mem_sdiff.mp hx).2
    exact ⟨e,in_edges σ h,destination σ odd h⟩

include odd in
theorem cardinal :
    (edges σ l).card + Fintype.card (Site m) = Fintype.card (Site (l*m)) := by
  have a : (roots l m).card = Fintype.card (Site m) := by
    have hu : Function.Injective (root l (m:=m)) :=
      Function.LeftInverse.injective (AxialCopies.root_cell odd)
    rw [roots,Finset.card_image_of_injective _ hu,Finset.card_univ]
  rw [vertices σ odd,← a,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.vertices
#print axioms XuGap.TreePaths.cardinal
