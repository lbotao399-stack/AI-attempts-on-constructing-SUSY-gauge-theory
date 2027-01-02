import PhysicalKeys.NoRepeat

/-! Any ordered enumeration of the support classes gives the exact exterior product, including empty classes and the zero test on repeated keys. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)
open OccupiedCover ActualFiniteSU2OverlapU01 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m a : ℕ} [NeZero m]
    {U : Ω → Config m} {X : Fin N → Site m} {Z : Y → Site m}
    {D : letter A C k → chains m}
variable [LinearOrder Y]
    {v w : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {p r : List (letter A C k)} (g : assigned A C k U X Z a D)
    (hp : contained A C k X a D p v) (hr : contained A C k X a D r w)
    (sep : Disjoint v w)

variable {I : Type} (verts : I → List (letter A C k))
    (areas : I → Finset (ActualNativeFaceSelectorBall851.Site m))
    (inside : ∀ i, contained A C k X a D (verts i) (areas i))
    (parity : ∀ i, Even (verts i).length)

variable [Fintype Y]

theorem empty (h : ℝ) (x : Ω) : reduced A C k h x [] = 1 := by
  simp [reduced,admissible,state,ActualWickOrderedRecords851.actualWickRecords,
    ActualWickOrderedRecords851.recordsValue,ActualWickOrderedRecords851.evaluateRecord,
    ActualWickOrderedRecords851.openProduct,ActualWickOrderedRecords851.pairProduct]

variable {J : Type} [DecidableEq J] (c : I → J)
    (diff : ∀ i j, c i ≠ c j → Disjoint (areas i) (areas j))

def piece (l : List I) (j : J) := l.filter (fun i => decide (c i = j))

theorem piece_tail (l : List I) {j u : J} (ne : u ≠ j) :
    piece c (l.filter (fun i => !(decide (c i = j)))) u = piece c l u := by
  rw [piece,List.filter_filter,piece]
  refine List.filter_congr fun i _ => ?_
  by_cases e : c i = u
  · simp [e,ne]
  · simp [e]

include g inside parity diff in
theorem component_product (h : ℝ) (x : Ω) (l : List I) (js : List J)
    (once : js.Nodup) (all : ∀ i ∈ l, c i ∈ js) :
    reduced A C k h x (l.flatMap verts) =
      (js.map (fun j => reduced A C k h x ((piece c l j).flatMap verts))).prod := by
  induction js generalizing l with
  | nil =>
    have e : l = [] := by
      cases l with
      | nil => rfl
      | cons i t => exact (List.not_mem_nil (all i List.mem_cons_self)).elim
    subst l
    exact empty A C k h x
  | cons j js ih =>
    let f := fun i => decide (c i = j)
    have apart : ∀ i u, f i ≠ f u → Disjoint (areas i) (areas u) :=
      fun i u d => diff i u fun e => d (by simp only [f,e])
    obtain ⟨free,once⟩ := List.nodup_cons.mp once
    have rem : ∀ i ∈ l.filter (fun u => !f u), c i ∈ js := by
      intro i hi
      obtain ⟨hl,ne⟩ := List.mem_filter.mp hi
      exact (List.mem_cons.mp (all i hl)).resolve_left (by simpa [f] using ne)
    rw [List.map_cons,List.prod_cons,split_reduced A C k g verts areas inside parity f apart,
      ih _ once rem]
    refine congrArg (fun t => reduced A C k h x ((piece c l j).flatMap verts) * t)
      (congrArg List.prod (List.map_congr_left ?_))
    intro u hu
    have ne : u ≠ j := fun eq => free (eq ▸ hu)
    dsimp only [f]
    rw [piece_tail c l ne]

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.empty
#print axioms XuGap.PhysicalKeys.piece
#print axioms XuGap.PhysicalKeys.piece_tail
#print axioms XuGap.PhysicalKeys.component_product
