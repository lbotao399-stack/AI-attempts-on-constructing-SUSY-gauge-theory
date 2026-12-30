import PhysicalKeys.LocalState

/-! The read regions of ordered blocks, including tests carried without any output letter. Equal physical keys necessarily belong to intersecting regions. -/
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

def supportOf {T : Type} [DecidableEq T] (s : I → Finset T) (l : List I) : Finset T :=
  l.foldr (fun i v => s i ∪ v) ∅

theorem support_iff {T : Type} [DecidableEq T] (s : I → Finset T) (l : List I) (x : T) :
    x ∈ supportOf s l ↔ ∃ i ∈ l, x ∈ s i := by
  induction l with
  | nil => simp [supportOf]
  | cons i l ih =>
    change x ∈ s i ∪ supportOf s l ↔ _
    simp only [Finset.mem_union,ih,List.mem_cons]
    aesop

theorem separated_support {T : Type} [DecidableEq T] (s : I → Finset T) (l t : List I)
    (ds : ∀ i ∈ l, ∀ j ∈ t, Disjoint (s i) (s j)) :
    Disjoint (supportOf s l) (supportOf s t) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,xi⟩ := (support_iff s l x).mp hx
  obtain ⟨j,hj,xj⟩ := (support_iff s t x).mp hy
  exact Finset.disjoint_left.mp (ds i hi j hj) xi xj

omit [LinearOrder Y] in
include inside in
theorem contains_all (l : List I) :
    contained A C k X a D (l.flatMap verts) (supportOf areas l) := by
  intro t ht z hz
  obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp ht
  exact (support_iff _ _ _).mpr ⟨i,hi,inside i t e hz⟩

omit [LinearOrder Y] in
include hp hr sep in
theorem distinct_keys (i : letter A C k) (hi : i ∈ p) (j : letter A C k) (hj : j ∈ r) :
    i.1 ≠ j.1 := by
  have u := hp i hi (read_inside ((D i).root a (X i.1)))
  have t := hr j hj (read_inside ((D j).root a (X j.1)))
  intro eq
  rw [eq] at u
  exact Finset.disjoint_left.mp sep u t

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.supportOf
#print axioms XuGap.PhysicalKeys.support_iff
#print axioms XuGap.PhysicalKeys.separated_support
#print axioms XuGap.PhysicalKeys.contains_all
#print axioms XuGap.PhysicalKeys.distinct_keys
