import PhysicalKeys.State
import OccupiedCover.Length
import OccupiedCover.Attached

/-! Choose two chains once for every physical label. All future words and fields use that same choice. -/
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

structure assigned [LinearOrder Y] (U : Ω → Config m) (X : Fin N → Site m) (Z : Y → Site m)
    (a : ℕ) (D : letter A C k → chains m) : Prop where
  localReads : ∀ t, located U X Z a 1 t.2 (D t)
  lengths : ∀ t, ((D t).size:ℝ)*a ≤ 2*a + 2*travel A C k t.2

theorem assign [LinearOrder Y] (ha : 0 ≤ α) (hb : 0 < a) (e : 8 ≤ α*a)
    (hk : (k:ℝ)+1 ≤ α*a) (o : routes U X Z A) (p : routes U X X C) :
    ∃ D, assigned A C k U X Z a D := by
  have pos : 0 < α := lt_of_le_of_ne ha fun g => by rw [← g] at e; norm_num at e
  have r (t : letter A C k) : ∃ d, located U X Z a (α*a/8) t.2 d :=
    locate ha hb (by positivity) (by linarith) hk o p t.2
  choose D hd using r
  exact ⟨D,fun t => (cheap pos e (hd t)).1,fun t => (cheap pos e (hd t)).2⟩

def contained (X : Fin N → Site m) (a : ℕ) (D : letter A C k → chains m)
    (w : List (letter A C k)) (v : Finset (ActualNativeFaceSelectorBall851.Site m)) :=
  ∀ t ∈ w, region a (centers (X t.1) (D t)) ⊆ v

def readChains (D : letter A C k → chains m) (τ : assignment A C k key) (i : Fin n) :=
  D ⟨key i,τ i⟩

theorem word_contained (X : Fin N → Site m) (a : ℕ) (D : letter A C k → chains m)
    (τ : assignment A C k key) (old : Finset (ActualNativeFaceSelectorBall851.Site m)) :
    contained A C k X a D (word A C k key τ)
      (attached old (X ∘ key) (readChains A C k key D τ) a) := by
  intro t ht z hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩)

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.assigned
#print axioms XuGap.PhysicalKeys.assign
#print axioms XuGap.PhysicalKeys.contained
#print axioms XuGap.PhysicalKeys.readChains
#print axioms XuGap.PhysicalKeys.word_contained
