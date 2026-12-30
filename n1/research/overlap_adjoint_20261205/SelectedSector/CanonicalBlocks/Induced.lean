import PhysicalKeys.Assembly

/-! Index the support graph by the actual positions in the supplied list. Unused indices cannot bridge components. Repeated values have distinct occurrence positions. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open RetainedPaths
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
    (l : List I) (reads : ∀ i ∈ l, contained A C k X a D (verts i) (areas i))
    (parity : ∀ i ∈ l, Even (verts i).length) [Fintype Y]

def positions {T : Type} (s : I → Finset T) (l : List I) :=
  groups (s ∘ l.get) (List.finRange l.length)

theorem position_component {T : Type} (s : I → Finset T) (l : List I)
    (t : List (Fin l.length)) (ht : t ∈ positions s l) :
    ∃ i : Fin l.length, ∀ j, j ∈ t ↔ Relation.EqvGen (touch (s ∘ l.get)) j i := by
  obtain ⟨i,_,e⟩ := group_mem (s ∘ l.get) (List.finRange l.length) t ht
  exact ⟨i,fun j => by simpa only [List.mem_finRange,true_and] using e j⟩

theorem expand_positions {T : Type} (r : I → List T) (l : List I) :
    (List.finRange l.length).flatMap (r ∘ l.get) = l.flatMap r := by
  change (List.finRange l.length).flatMap (fun i => r (l.get i)) = _
  rw [← List.flatMap_map,List.map_get_finRange]

include g reads parity in
theorem induced_product (h : ℝ) (x : Ω) :
    reduced A C k h x (l.flatMap verts) =
      ((positions areas l).map fun t => reduced A C k h x (t.flatMap (verts ∘ l.get))).prod := by
  rw [← expand_positions verts l]
  exact intersection_product A C k g (verts ∘ l.get) (areas ∘ l.get)
    (fun i => reads _ (l.get_mem i)) (fun i => parity _ (l.get_mem i)) h x (List.finRange l.length)

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.positions
#print axioms XuGap.CanonicalBlocks.position_component
#print axioms XuGap.CanonicalBlocks.expand_positions
#print axioms XuGap.CanonicalBlocks.induced_product
