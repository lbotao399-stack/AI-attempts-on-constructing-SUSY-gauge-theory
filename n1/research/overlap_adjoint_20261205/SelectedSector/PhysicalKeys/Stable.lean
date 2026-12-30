import PhysicalKeys.Blocks

/-! Stable partition of the actual word. Only even vertices from distinct support classes pass one another. -/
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

variable [Fintype Y] (f : I → Bool)
    (apart : ∀ i j, f i ≠ f j → Disjoint (areas i) (areas j))

include g inside parity apart in
theorem stable (h : ℝ) (x : Ω) (l : List I) (pre : List (letter A C k)) :
    state A C k h x (pre ++ l.flatMap verts) =
    state A C k h x (pre ++ ((l.filter f).flatMap verts ++
      (l.filter (fun i => !f i)).flatMap verts)) := by
  induction l generalizing pre with
  | nil => rfl
  | cons i l ih =>
    have e := ih (pre ++ verts i)
    rw [List.append_assoc,List.append_assoc] at e
    rw [List.flatMap_cons,e]
    cases hi : f i with
    | true =>
      simp only [List.filter_cons,hi,Bool.not_true,Bool.false_eq_true,if_false,if_true,
        List.flatMap_cons,List.append_assoc]
    | false =>
      have ds : Disjoint (areas i) (supportOf areas (l.filter f)) := by
        refine Finset.disjoint_left.mpr fun z hz u => ?_
        obtain ⟨j,hj,hz'⟩ := (support_iff _ _ _).mp u
        exact Finset.disjoint_left.mp (apart i j (by simp [hi,(List.mem_filter.mp hj).2])) hz hz'
      simp only [List.filter_cons,hi,Bool.not_false,Bool.false_eq_true,if_false,if_true,
        List.flatMap_cons]
      exact even A C k g (inside i) (contains_all A C k verts areas inside (l.filter f))
        ds h x pre _ (parity i)

include g inside parity apart in
theorem split_state (h : ℝ) (x : Ω) (l : List I) :
    state A C k h x (l.flatMap verts) =
      state A C k h x ((l.filter f).flatMap verts) *
        state A C k h x ((l.filter (fun i => !f i)).flatMap verts) := by
  refine (stable A C k g verts areas inside parity f apart h x l []).trans ?_
  apply factor A C k g (contains_all A C k verts areas inside (l.filter f))
    (contains_all A C k verts areas inside (l.filter (fun i => !f i)))
  refine separated_support areas _ _ fun i hi j hj => apart i j ?_
  have h1 := (List.mem_filter.mp hi).2
  have h2 := (List.mem_filter.mp hj).2
  simp only [Bool.not_eq_true'] at h2
  simp [h1,h2]

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.stable
#print axioms XuGap.PhysicalKeys.split_state
