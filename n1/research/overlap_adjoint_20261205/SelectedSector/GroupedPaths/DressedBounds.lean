import GroupedPaths.EndIdentities

/-! The leading free columns carry the fine endpoint price. Only the error is multiplied by the coarser two-sided budget. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open Matrix
variable {Ω F G J : Type} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] {α t δ : ℝ}

variable {V : Transfer Ω F G J} {C : Ω → Matrix (F ⊕ G) J ℂ}
    {WF : Ω → Matrix (F ⊕ G) F ℂ} {WG : Ω → Matrix (F ⊕ G) G ℂ}
    {e r : ℝ} (ht : SmallChart t δ) (ha : 0 ≤ α) (inv : Resolves V.projection V.compressed C)
    (bg : Admits α (fun x => V.B x - 1) δ)

include ht ha bg in
omit [DecidableEq G] [DecidableEq J] in
theorem internal_cap (free : Admits α WF (t^5))
    (err : Admits α (fun x => C x * V.AF x - WF x) (38*δ*t^16)) :
    Admits α (V.internal C) (2*t^5) ∧
    Admits α (fun x => 1 - V.internal C x) (3*t^5) := by
  have h := dressed_column ht ha free.split.1 (column_split err).1 bg
  have m : Admits α (V.internal C) (2*t^5) := by
    refine ((h.add free.split.1 ha).mono ?_).congr (fun x => ?_)
    · linarith only [ht.bound (show 16 ≤ 18 by decide), one_le_pow₀ ht.one (n := 5)]
    · rw [sub_add_cancel, Transfer.internal, Matrix.mul_assoc]
  refine ⟨m, (Admits.unit.sub m ha).mono ?_⟩
  linarith only [one_le_pow₀ ht.one (n := 5)]

include ht ha inv bg in
theorem hole_cap (free : Admits α WG (t^5))
    (err : Admits α (fun x => C x * V.AG x - WG x) (38*δ*t^16))
    (lead : Directional α (fun x => (WG x).toRows₁) e r) :
    Directional α (V.holeEnd C) (e+40*δ*t^16) (r+40*δ*t^16) := by
  have h := dressed_column ht ha free.split.1 (column_split err).1 bg
  refine lead.correct (h.congr (fun x => ?_)) ha
  rw [(inv.ends x).2.1]

include ht ha inv in
omit [DecidableEq F] in
theorem graph_cap (free : Admits α (fun x => 1 - V.H x - (WG x).toRows₂) (δ*t^4))
    (err : Admits α (fun x => C x * V.AG x - WG x) (38*δ*t^16)) :
    Admits α (V.outputGraph C) (39*δ*t^16) := by
  refine ((free.sub (column_split err).2 ha).mono ?_).congr (fun x => ?_)
  · linarith only [ht.mono (show 4 ≤ 16 by decide)]
  · rw [(inv.ends x).2.2]
    abel

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.internal_cap
#print axioms XuGap.GroupedPaths.hole_cap
#print axioms XuGap.GroupedPaths.graph_cap
