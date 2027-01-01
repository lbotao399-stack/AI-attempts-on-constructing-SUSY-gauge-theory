import TreePaths.Unique

/-! Identify the eliminated positive link by its later endpoint, allowing either a positive or a negative final step. -/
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

def ends (e : Link (l*m)) (x : Site (l*m)) : Prop :=
  ∃ (p : List Step) (s : Step), route σ l x = p ++ [s] ∧ e = stepRead (endSigned (source l m x) p) s

def child (e : Link (l*m)) : Site (l*m) :=
  if (route σ l e.1).length < (route σ l (advance e.1 e.2)).length then advance e.1 e.2 else e.1

include odd in
theorem later (a : e ∈ edges σ l) : ends σ e (child σ e) := by
  obtain ⟨h,b|b⟩ := adjacent σ odd a
  · have u : child σ e = advance e.1 e.2 := by simp [child,b]
    rw [u]
    refine ⟨_,_,b,?_⟩
    rw [← h,endpoint,stepRead]
  · have u : child σ e = e.1 := by simp [child,b]
    rw [u]
    refine ⟨_,_,b,?_⟩
    rw [h,endpoint,stepRead,retreat_advance]

theorem sole {d : Link (l*m)} (a : ends σ e x) (b : ends σ d x) : e = d := by
  obtain ⟨p,s,h,rfl⟩ := a
  obtain ⟨q,t,k,rfl⟩ := b
  have v := h.symm.trans k
  have m := congrArg List.length v
  simp only [length_append,length_cons,length_nil] at m
  obtain ⟨rfl,e⟩ := List.append_inj v (by omega)
  rw [List.singleton_inj.mp e]

theorem in_edges (h : ends σ e x) : e ∈ edges σ l := by
  obtain ⟨p,s,h,rfl⟩ := h
  refine (used σ).mpr ⟨x,?_⟩
  rw [h,AxialCopies.read_append]
  simp [pathReads]

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.ends
#print axioms XuGap.TreePaths.child
#print axioms XuGap.TreePaths.later
#print axioms XuGap.TreePaths.sole
#print axioms XuGap.TreePaths.in_edges
