import TreePaths.Terminal

/-! Every nonroot has a unique parent edge. In particular the ordered construction never charges both orientations of one link. -/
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
theorem destination (a : ends σ e x) : child σ e = x := by
  obtain ⟨p,s,h,rfl⟩ := a
  have u := endpoint σ x
  rw [h,endSigned_append,endSigned,endSigned] at u
  have v := (stop σ odd (x:=x) (p:=p) (by rw [h]; exact prefix_append ..)).2
  cases s with
  | inl i =>
    rw [stepEnd] at u
    simp only [child,stepRead,u,h,v,List.length_append,List.length_cons,List.length_nil]
    exact if_pos (by omega)
  | inr i =>
    rw [stepEnd] at u
    simp only [child,stepRead,advance_retreat]; simp only [v,u,h,List.length_append,List.length_cons,List.length_nil]
    exact if_neg (by omega)

def roots (l m : ℕ) [NeZero l] [NeZero m] :=
  Finset.univ.image (root l (m:=m))

include odd in
theorem not_root (a : e ∈ edges σ l) : child σ e ∉ roots l m := by
  intro b
  obtain ⟨z,_,k⟩ := Finset.mem_image.mp b
  obtain ⟨p,s,h,_⟩ := later σ odd a
  rw [← k,start σ odd] at h
  simp at h

theorem has_parent (a : x ∉ roots l m) : ∃ e, ends σ e x := by
  have h : route σ l x ≠ [] := by
    intro k
    have v := endpoint σ x
    rw [k,endSigned] at v
    exact a (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,v⟩)
  suffices ∃ p s, route σ l x = p ++ [s] by
    obtain ⟨p,s,e⟩ := this
    exact ⟨_,p,s,e,rfl⟩
  generalize route σ l x = q at *
  induction q using List.reverseRecOn with
  | nil => contradiction
  | append_singleton p s => exact ⟨p,s,rfl⟩

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.destination
#print axioms XuGap.TreePaths.roots
#print axioms XuGap.TreePaths.not_root
#print axioms XuGap.TreePaths.has_parent
