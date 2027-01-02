import PhysicalKeys.Components

/-! Take the equivalence closure of genuine support intersections. The resulting components use only the vertices of the complete supplied roster. -/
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

def touch {T : Type} (s : I → Finset T) (i j : I) := ¬Disjoint (s i) (s j)

def component {T : Type} (s : I → Finset T) (i : I) := Quot.mk (touch s) i

theorem same_component {T : Type} (s : I → Finset T) (i j : I) :
    component s i = component s j ↔ Relation.EqvGen (touch s) i j := Quot.eq

theorem apart_components {T : Type} (s : I → Finset T)
    (i j : I) (ne : component s i ≠ component s j) : Disjoint (s i) (s j) := by
  by_contra e
  exact ne (Quot.sound e)

open Classical in
def groups {T : Type} (s : I → Finset T) (l : List I) :=
  ((l.map (component s)).dedup).map (piece (component s) l)

theorem group_mem {T : Type} (s : I → Finset T) (l t : List I) (ht : t ∈ groups s l) :
    ∃ i ∈ l, ∀ j, j ∈ t ↔ j ∈ l ∧ Relation.EqvGen (touch s) j i := by
  classical
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hq)
  refine ⟨i,hi,fun j => ?_⟩
  simp only [piece,List.mem_filter,decide_eq_true_eq,same_component]

theorem group_exists {T : Type} (s : I → Finset T) (l : List I) {i : I} (hi : i ∈ l) :
    ∃ t ∈ groups s l, i ∈ t := by
  classical
  exact ⟨piece (component s) l (component s i),
    List.mem_map.mpr ⟨_,List.mem_dedup.mpr (List.mem_map_of_mem hi),rfl⟩,
    List.mem_filter.mpr ⟨hi,decide_eq_true rfl⟩⟩

variable [Fintype Y]

include g inside parity in
theorem intersection_product (h : ℝ) (x : Ω) (l : List I) :
    reduced A C k h x (l.flatMap verts) =
    ((groups areas l).map (fun t => reduced A C k h x (t.flatMap verts))).prod := by
  classical
  rw [groups,List.map_map]
  exact component_product A C k g verts areas inside parity (component areas)
    (apart_components areas) h x l _ (List.nodup_dedup _)
    (fun _ hi => List.mem_dedup.mpr (List.mem_map_of_mem hi))

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.touch
#print axioms XuGap.PhysicalKeys.component
#print axioms XuGap.PhysicalKeys.same_component
#print axioms XuGap.PhysicalKeys.apart_components
#print axioms XuGap.PhysicalKeys.groups
#print axioms XuGap.PhysicalKeys.group_mem
#print axioms XuGap.PhysicalKeys.group_exists
#print axioms XuGap.PhysicalKeys.intersection_product
