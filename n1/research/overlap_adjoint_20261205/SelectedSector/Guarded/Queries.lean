import Guarded.Stencil
import ConnectedGas.Decorated

/-! The actual decorated support determines both the interior profile coordinates and every queried coarse site, including all decisions on a zero reading. -/
namespace XuGap.Guarded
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


variable {J : Type} [Fintype J] (o : Index) (H b a : ℕ)
    (links : J ↪ ActualFiniteSU2OverlapU01.Link (L*m))
    (X : Fin N → ActualFiniteSU2OverlapU01.Site (L*m)) (D : letter A C k → chains (L*m))

def queries (v : PhysicalKeys.roster A C k key s q h) :=
  window o links H b (attached (old v.1) (X ∘ key v.1) (paths A C k key D v) a)

theorem query_is_support (v : PhysicalKeys.roster A C k key s q h) :
    (queries A C k key old o H b a links X D v).query =
      enlarged A C k key old o (H+600) b a X D v := rfl

theorem same_tensor (u v : PhysicalKeys.roster A C k key s q h)
    (sites : old u.1 = old v.1) (e : Fin (d u.1) ≃ Fin (d v.1))
    (loc : ∀ i, X (key u.1 i) = X (key v.1 (e i)))
    (path : ∀ i, paths A C k key D u i = paths A C k key D v (e i)) :
    queries A C k key old o H b a links X D u = queries A C k key old o H b a links X D v := by
  unfold queries
  rw [sites]
  exact whole_record o links H b _ _ _ a _ _ e loc path

end
end XuGap.Guarded
#print axioms XuGap.Guarded.queries
#print axioms XuGap.Guarded.query_is_support
#print axioms XuGap.Guarded.same_tensor
