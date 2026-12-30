import PhysicalKeys.Intersection

/-! Decorate every input occurrence, then build its read set from its own choices. The full incoming list is ordered exactly as in the physical table. -/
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

variable {I : Type} (slots : I → List (Fin n))
    (base : I → Finset (ActualNativeFaceSelectorBall851.Site m))

def decorate (τ : assignment A C k key) (i : I) : List (letter A C k) :=
  (slots i).map (fun j => ⟨key j,τ j⟩)

def areasOf (X : Fin N → Site m) (a : ℕ) (D : letter A C k → chains m)
    (τ : assignment A C k key) (i : I) :=
  base i ∪ supportOf (fun j => region a (centers (X (key j))
    (readChains A C k key D τ j))) (slots i)

theorem decorations_local (X : Fin N → Site m) (a : ℕ) (D : letter A C k → chains m)
    (τ : assignment A C k key) (i : I) :
    contained A C k X a D (decorate A C k key slots τ i)
      (areasOf A C k key slots base X a D τ i) := by
  intro t ht z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  exact Finset.mem_union_right _ ((support_iff _ _ _).mpr ⟨j,hj,hz⟩)

theorem only_own (X : Fin N → Site m) (a : ℕ) (D : letter A C k → chains m)
    (τ υ : assignment A C k key) (i : I) (e : ∀ j ∈ slots i, τ j = υ j) :
    decorate A C k key slots τ i = decorate A C k key slots υ i ∧
    areasOf A C k key slots base X a D τ i = areasOf A C k key slots base X a D υ i := by
  constructor
  · exact List.map_congr_left fun j hj => by rw [e j hj]
  · ext z
    simp only [areasOf,Finset.mem_union,support_iff]
    apply or_congr_right
    exact exists_congr fun j => and_congr_right fun hj => by simp only [readChains,e j hj]

theorem full_order (τ : assignment A C k key) (l : List I)
    (e : l.flatMap slots = List.finRange n) :
    l.flatMap (decorate A C k key slots τ) = word A C k key τ := by
  rw [word,← e,List.map_flatMap]
  rfl

theorem allowed (τ : assignment A C k key) :
    admissible A C k (word A C k key τ) := by
  rw [admissible,word,List.map_map]
  exact List.Nodup.map key.injective (List.nodup_finRange n)

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.decorate
#print axioms XuGap.PhysicalKeys.areasOf
#print axioms XuGap.PhysicalKeys.decorations_local
#print axioms XuGap.PhysicalKeys.only_own
#print axioms XuGap.PhysicalKeys.full_order
#print axioms XuGap.PhysicalKeys.allowed
