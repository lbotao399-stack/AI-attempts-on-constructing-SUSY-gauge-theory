import TreePaths.Centered

/-! Realize the chosen root paths and prove their exact consistency under stopping at any prefix. The tree order is read at the physical parent cell. -/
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

def route (l : ℕ) [NeZero l] (x : Site (l*m)) :=
  traverse (ofFn (σ (cell l m (center l) x))) (shift l m x)

theorem endpoint (x : Site (l*m)) :
    endSigned (source l m x) (route σ l x) = x := by
  apply Guarded.anchor_injective
  rw [← SignedRows.route_site,route,net]
  exact AxialCopies.decomposition x

theorem depth (odd : l = 2*(l/2)+1) (x : Site (l*m)) :
    (route σ l x).length ≤ 4*l := by
  refine (length _ _ (AxialCopies.half_bound odd x)).trans ?_
  rw [length_ofFn]
  omega

theorem start (odd : l = 2*(l/2)+1) (z : Site m) : route σ l (root l z) = [] := by
  rw [route,origin odd,zero]

theorem stop (odd : l = 2*(l/2)+1) (h : p <+: route σ l x) :
    let y := endSigned (source l m x) p
    cell l m (center l) y = cell l m (center l) x ∧ route σ l y = p := by
  intro y
  obtain ⟨hp,hq⟩ := prefix_net (σ (cell l m (center l) x)) h
  obtain ⟨hc,hs⟩ := unique (z:=cell l m (center l) x) odd
    (SignedRows.route_site (source l m x) p) (fun i => (hq i).trans (AxialCopies.half_bound odd x i))
  exact ⟨hc,by unfold y; rw [route,hc,hs,hp]⟩

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.route
#print axioms XuGap.TreePaths.endpoint
#print axioms XuGap.TreePaths.depth
#print axioms XuGap.TreePaths.start
#print axioms XuGap.TreePaths.stop
