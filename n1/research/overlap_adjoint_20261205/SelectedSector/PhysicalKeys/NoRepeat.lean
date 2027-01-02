import PhysicalKeys.Stable

/-! The distinct-key test for the original reduced input is componentwise. Overlaps of unreduced comparison coordinates must already be included in the base supports. -/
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

def admissible (l : List (letter A C k)) := (l.map Sigma.fst).Nodup

omit [LinearOrder Y] [Fintype Y] in
include hp hr sep in
theorem no_repeat : admissible A C k (p ++ r) ↔ admissible A C k p ∧ admissible A C k r := by
  rw [admissible,List.map_append,List.nodup_append]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  intro h
  refine ⟨h.1,h.2,?_⟩
  intro i hi j hj
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hi
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
  exact distinct_keys A C k hp hr sep s hs t ht

omit [LinearOrder Y] [Fintype Y] in
include inside apart in
theorem filter_test (l : List I) :
    admissible A C k (l.flatMap verts) ↔
      admissible A C k ((l.filter f).flatMap verts) ∧
      admissible A C k ((l.filter (fun i => !f i)).flatMap verts) := by
  have e := (List.filter_append_perm f l).flatMap_right verts
  rw [List.flatMap_append] at e
  refine (e.map Sigma.fst).nodup_iff.symm.trans ?_
  apply no_repeat A C k (contains_all A C k verts areas inside (l.filter f))
    (contains_all A C k verts areas inside (l.filter (fun i => !f i)))
  refine separated_support areas _ _ fun i hi j hj => apart i j ?_
  have h1 := (List.mem_filter.mp hi).2
  have h2 := (List.mem_filter.mp hj).2
  simp only [Bool.not_eq_true'] at h2
  simp [h1,h2]

open Classical in
def reduced (h : ℝ) (x : Ω) (l : List (letter A C k)) : ExteriorAlgebra ℂ (Y →₀ ℂ) :=
  if admissible A C k l then state A C k h x l else 0

include g inside parity apart in
theorem split_reduced (h : ℝ) (x : Ω) (l : List I) :
    reduced A C k h x (l.flatMap verts) =
      reduced A C k h x ((l.filter f).flatMap verts) *
        reduced A C k h x ((l.filter (fun i => !f i)).flatMap verts) := by
  classical
  have d := filter_test A C k verts areas inside f apart l
  have s := split_state A C k g verts areas inside parity f apart h x l
  by_cases e : admissible A C k ((l.filter f).flatMap verts)
  · by_cases t : admissible A C k ((l.filter (fun i => !f i)).flatMap verts)
    · simp only [reduced,d,e,t,and_self,if_true,s]
    · simp [reduced,d,t]
  · simp [reduced,d,e]

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.admissible
#print axioms XuGap.PhysicalKeys.no_repeat
#print axioms XuGap.PhysicalKeys.filter_test
#print axioms XuGap.PhysicalKeys.reduced
#print axioms XuGap.PhysicalKeys.split_reduced
