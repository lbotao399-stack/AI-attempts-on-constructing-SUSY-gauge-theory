import TreePaths.Adjacent

/-! Transport from the physical root, with ordered products and the stored predecessor on every negative step. It fixes the root and depends only on the tree links. -/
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

def frame (x : Site (l*m)) : SU2 := travel U (source l m x) (route σ l x)

include odd in
theorem rooted (z : Site m) : frame σ U (root l z) = 1 := by
  rw [frame,start σ odd,TreeSlice.empty]

theorem same {n : ℕ} [NeZero n] {U V : Config n} {x : Site n}
    (a : ∀ e ∈ pathReads x p, U e = V e) :
    travel U x p = travel V x p := by
  induction p generalizing x with
  | nil => rw [TreeSlice.empty,TreeSlice.empty]
  | cons s p ih =>
    rw [TreeSlice.cons,TreeSlice.cons,a _ (by simp [pathReads]),
      ih (fun e he => a e (by simp [pathReads,he]))]

theorem depends (a : ∀ e ∈ edges σ l, U e = V e) :
    frame σ U = frame σ V := by
  funext x
  exact same (fun e h => a e ((used σ).mpr ⟨x,h⟩))

theorem propagate (a : source l m x = source l m y)
    (b : route σ l y = route σ l x ++ [s]) :
    frame σ U y = frame σ U x * travel U x [s] := by
  rw [frame,frame,b,← a,TreeSlice.append,endpoint]

include odd in
theorem tree_one (he : e ∈ edges σ l) : gauge (frame σ U) U e = 1 := by
  obtain ⟨a,b|b⟩ := adjacent σ odd he
  · have h := propagate σ U a b
    simp only [TreeSlice.cons,TreeSlice.empty,mul_one,PatchGap.letter,stepRead,AxialCopies.orient,
      if_true,Prod.mk.eta] at h
    rw [PatchGap.gauge,h,mul_inv_cancel]
  · have h := propagate σ U a.symm b
    simp only [TreeSlice.cons,TreeSlice.empty,mul_one,PatchGap.letter,stepRead,AxialCopies.orient,
      Bool.false_eq_true,if_false,retreat_advance,Prod.mk.eta] at h
    rw [PatchGap.gauge,h,mul_assoc _ _ (U e),inv_mul_cancel,mul_one,mul_inv_cancel]

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.frame
#print axioms XuGap.TreePaths.rooted
#print axioms XuGap.TreePaths.same
#print axioms XuGap.TreePaths.depends
#print axioms XuGap.TreePaths.propagate
#print axioms XuGap.TreePaths.tree_one
