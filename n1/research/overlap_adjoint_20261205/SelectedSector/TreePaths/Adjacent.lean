import TreePaths.Forest

/-! Each edge joins successive depths in one physical block. Its later endpoint has the earlier endpoint route followed by the appropriate signed step. -/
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

theorem adjacent (odd : l = 2*(l/2)+1) (h : e ∈ edges σ l) :
    let y := advance e.1 e.2
    source l m e.1 = source l m y ∧
    (route σ l y = route σ l e.1 ++ [.inl e.2] ∨
      route σ l e.1 = route σ l y ++ [.inr e.2]) := by
  obtain ⟨x,he⟩ := (used σ).mp h
  obtain ⟨p,s,hp,rfl⟩ := occurrence he
  obtain ⟨a,b⟩ := prior σ odd hp
  cases s with
  | inl i => exact ⟨a,Or.inl b⟩
  | inr i =>
    simp only [stepEnd] at a b
    simp only [stepRead,advance_retreat]
    exact ⟨a.symm,Or.inr b⟩

theorem internal (odd : l = 2*(l/2)+1) (h : e ∈ edges σ l) :
    cell l m (center l) e.1 = cell l m (center l) (advance e.1 e.2) := by
  have hs := congrArg (cell l m (center l)) (adjacent σ odd h).1
  simpa only [source,AxialCopies.root_cell odd] using hs

theorem no_loop (odd : l = 2*(l/2)+1) (h : e ∈ edges σ l) :
    advance e.1 e.2 ≠ e.1 := by
  intro k
  rcases (adjacent σ odd h).2 with b|b <;> rw [k] at b <;>
    have t := congrArg List.length b <;> simp at t

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.adjacent
#print axioms XuGap.TreePaths.internal
#print axioms XuGap.TreePaths.no_loop
