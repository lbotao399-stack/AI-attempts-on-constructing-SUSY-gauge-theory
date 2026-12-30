import SpcEnergy

/-! Extend a single letter, first by continuity in the test, then by label linearity. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff SchwartzMap InnerProductSpace
open GoT GoT.Theory SpacetimeMixing MixedVacuum SectorValue
namespace SectorSeparable
variable {T : Theory} {s : Set T.L} {d : Set Test}

theorem extend (b : EnergyBound T) (p : List (T.L × Test)) (k : ℕ)
    (v : T.U.smooth) (M : Submodule ℂ T.H) (closed : IsClosed (M : Set T.H))
    (h : ∀ V ∈ s, ∀ f ∈ d, (T.U.energy k (word T p (T.field V f v)) : T.H) ∈ M)
    {V : T.L} (hV : V ∈ Submodule.span ℂ s) {f : Test} (hf : f ∈ closure d) :
    (T.U.energy k (word T p (T.field V f v)) : T.H) ∈ M := by
  induction hV using Submodule.span_induction with
  | mem V hv =>
    have u : MapsTo (fun g : Test => (T.U.energy k (word T p (T.field V g v)) : T.H))
        d (M : Set T.H) := fun {_} hg => h V hv _ hg
    exact u.closure_left (slot b p k V v) closed hf
  | zero => simp
  | add x y _ _ i j =>
    simp only [map_add,LinearMap.add_apply,Submodule.coe_add]
    exact M.add_mem i j
  | smul a x _ i =>
    simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul]
    exact M.smul_mem a i

#print axioms SectorSeparable.extend
end SectorSeparable
