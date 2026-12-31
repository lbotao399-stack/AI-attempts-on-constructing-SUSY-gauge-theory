import InteriorJets.WindowSize
import Guarded.Queries

/-! The old root forces positive span. Hence all guard positions counted with repetition cost a fixed multiple of the span used in the connected test. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths ConnectedGas
open GroupedPaths OccupiedCover PhysicalKeys
variable {Ω Y I : Type} {N : ℕ} {α s q B R h η : ℝ} {d : I → ℕ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : ∀ i, Fin (d i) ↪ Fin N)

open ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {a L m : ℕ} [NeZero m] [NeZero L] (root : I → Site (L*m)) (old : I → Finset (Site (L*m)))
    {U : Ω → ActualFiniteSU2OverlapU01.Config (L*m)}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site (L*m)}
    {Z : Y → ActualFiniteSU2OverlapU01.Site (L*m)} {D : letter A C k → chains (L*m)}

variable [LinearOrder Y] {δ : ℝ}
    (assignment : assigned A C k U X Z a D)
    (o : Index) (H j b : ℕ) (z : Site m)

    (pos : 0 < b) (fine : a ≤ 2*b)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
open Guarded
variable {J : Type} [Fintype J] (links : J ↪ ActualFiniteSU2OverlapU01.Link (L*m))

def multiplier (L H b : ℕ) : ℕ := 2 * tileCount H * (2*b+1)^4 * (L^4*4)

include assignment pos fine base occ in
theorem multiplicity (t : PhysicalKeys.roster A C k key s q h) :
    (queries A C k key old o H b a links X D t).guards.length ≤
      multiplier L H b * ConnectedGas.size A C k key old a D t := by
  let r := ConnectedGas.size A C k key old a D t
  have hr : 1 ≤ r := (positive_cover a (old t.1) ⟨_,base t.1⟩).trans
    (Nat.le_add_right _ _)
  have walks : ∀ i, (paths A C k key D t i).joins a ((X ∘ key t.1) i) :=
    fun i => (assignment.localReads ⟨key t.1 i,selection A C k key t i⟩).joined
  have geo := complete_cover (X := X ∘ key t.1) o H pos fine (occ t.1) walks
  have h := compress H hr geo
  unfold queries
  refine (window_size o links H b _).trans ?_
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)).trans_eq (by
    unfold multiplier r
    ring)

include assignment pos fine base occ in
theorem word_count {n : ℕ} (u : Fin n → PhysicalKeys.roster A C k key s q h) :
    (∑ i, ((queries A C k key old o H b a links X D (u i)).guards.length:ℝ)) ≤
      multiplier L H b * ((∑ i, ConnectedGas.size A C k key old a D (u i):ℕ):ℝ) := by
  exact_mod_cast (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    multiplicity A C k key root old assignment o H b pos fine base occ links (u i)).trans_eq
      (Finset.mul_sum _ _ _).symm

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.multiplier
#print axioms XuGap.InteriorJets.multiplicity
#print axioms XuGap.InteriorJets.word_count
