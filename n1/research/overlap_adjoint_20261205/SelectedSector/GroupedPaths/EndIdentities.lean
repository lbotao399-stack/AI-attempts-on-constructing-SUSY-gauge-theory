import GroupedPaths.Compression

/-! The full compressed inverse gives the actual oblique contraction, both ends and the output graph at every field. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open Matrix
variable {Ω F G J : Type} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] {α t δ : ℝ}

variable {V : Transfer Ω F G J} {C : Ω → Matrix (F ⊕ G) J ℂ}

def Transfer.internal (V : Transfer Ω F G J) (C : Ω → Matrix (F ⊕ G) J ℂ) (x : Ω) :=
  V.B x * (C x).toRows₁ * V.AF x

def Transfer.particleEnd (V : Transfer Ω F G J) (C : Ω → Matrix (F ⊕ G) J ℂ) (x : Ω) :=
  (C x).toRows₂ * V.AF x

def Transfer.holeEnd (V : Transfer Ω F G J) (C : Ω → Matrix (F ⊕ G) J ℂ) (x : Ω) :=
  V.B x * (C x).toRows₁ * V.AG x * V.H x

def Transfer.outputGraph (V : Transfer Ω F G J) (C : Ω → Matrix (F ⊕ G) J ℂ) (x : Ω) :=
  -((C x).toRows₂ * V.AG x * V.H x)

omit [DecidableEq F] in
theorem Resolves.ends (k : Resolves V.projection V.compressed C) (x : Ω) :
    V.internal C x * V.internal C x = V.internal C x ∧
    V.holeEnd C x = V.B x * ((C x).toRows₁ * V.AG x) ∧
    V.outputGraph C x = 1 - V.H x - (C x).toRows₂ * V.AG x :=
  transfer_identities _ _ _ _ _ _ (k.ran x) (k.left x)

structure EndBounds (α t δ e r : ℝ) (V : Transfer Ω F G J) (C : Ω → Matrix (F ⊕ G) J ℂ) :
    Prop where
  projection : ∀ x, V.internal C x * V.internal C x = V.internal C x
  internal : Admits α (V.internal C) (2*t^5)
  complement : Admits α (fun x => 1 - V.internal C x) (3*t^5)
  particle : Directional α (V.particleEnd C) (r+40*δ*t^16) (e+40*δ*t^16)
  hole : Directional α (V.holeEnd C) (e+40*δ*t^16) (r+40*δ*t^16)
  graph : Admits α (V.outputGraph C) (39*δ*t^16)

omit [DecidableEq F] [DecidableEq G] [DecidableEq J] in
theorem directed_end {W V : Ω → Matrix F G ℂ} {e r : ℝ}
    (ht : SmallChart t δ) (ha : 0 ≤ α)
    (lead : Directional α W e r) (err : Admits α (fun x => V x - W x) (38*δ*t^16)) :
    Directional α V (e+40*δ*t^16) (r+40*δ*t^16) := by
  have tp := ht.pos
  have dp := ht.nn
  exact lead.correct (err.mono (by linarith only [show 0 ≤ δ*t^16 by positivity])) ha

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Transfer.internal
#print axioms XuGap.GroupedPaths.Transfer.particleEnd
#print axioms XuGap.GroupedPaths.Transfer.holeEnd
#print axioms XuGap.GroupedPaths.Transfer.outputGraph
#print axioms XuGap.GroupedPaths.Resolves.ends
#print axioms XuGap.GroupedPaths.EndBounds
#print axioms XuGap.GroupedPaths.directed_end
