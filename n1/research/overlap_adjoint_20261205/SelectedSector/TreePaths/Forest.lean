import TreePaths.Route

/-! The edge set is the union of actual stored positive links on the routes. It provides the Paths input used by the axial comparison and the moving-window estimates. -/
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

def edges (l : ℕ) [NeZero l] : Finset (Link (l*m)) :=
  Finset.univ.biUnion fun x => (pathReads (source l m x) (route σ l x)).toFinset

theorem used : e ∈ edges σ l ↔ ∃ x, e ∈ pathReads (source l m x) (route σ l x) := by
  simp [edges]

def paths (l : ℕ) [NeZero l] (odd : l = 2*(l/2)+1) : AxialCopies.Paths l m (edges σ l) where
  route := route σ l
  reach := endpoint σ
  depth := depth σ odd
  uses x _ h := (used σ).mpr ⟨x,h⟩

theorem occurrence {n : ℕ} [NeZero n] {x : Site n} {e : Link n}
    (he : e ∈ pathReads x p) :
    ∃ q s, q ++ [s] <+: p ∧ e = stepRead (endSigned x q) s := by
  induction p generalizing x with
  | nil => simp [pathReads] at he
  | cons i p ih =>
    rw [pathReads,List.mem_cons] at he
    rcases he with h|h
    · exact ⟨[],i,⟨p,rfl⟩,h⟩
    obtain ⟨q,s,⟨r,hr⟩,a⟩ := ih h
    exact ⟨i::q,s,⟨r,by rw [List.cons_append,List.cons_append,hr]⟩,a⟩

theorem prior (odd : l = 2*(l/2)+1)
    (h : p ++ [s] <+: route σ l x) :
    let y := endSigned (source l m x) p
    let z := stepEnd y s
    source l m y = source l m z ∧ route σ l z = route σ l y ++ [s] := by
  obtain ⟨a,b⟩ := stop σ odd ((prefix_append p [s]).trans h)
  obtain ⟨u,v⟩ := stop σ odd h
  simp only [endSigned_append,endSigned] at u v
  exact ⟨congrArg (root l) (a.trans u.symm),by rw [b]; exact v⟩

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.edges
#print axioms XuGap.TreePaths.used
#print axioms XuGap.TreePaths.paths
#print axioms XuGap.TreePaths.occurrence
#print axioms XuGap.TreePaths.prior
