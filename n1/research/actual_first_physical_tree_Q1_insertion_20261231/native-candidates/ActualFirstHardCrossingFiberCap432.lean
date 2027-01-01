import ActualCompoundOwnerAncestorCounts432

/-! Conservative actual fixed-first crossing fiber bound for full
hard-fine tree gap. Direction is fixed by the literal coarse bond;
only the original physical hard-compound parent fiber is counted.
The sharper geometric (2L)^3 is unnecessary at fixed first L.
No assertion of modular crossing equivalence at a degenerate period. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)

/-- Any true selected lifted crossing family with physical start
parent p fits inside the original compound fiber. This estimate
allows even extra starts as a positive upper bound; it is not a new
actual crossing roster or support rule. -/
theorem actualFirstHardCrossingStartCap432
    (cutN:Paper.Lattice N)(cutM:Paper.Lattice M)(p:Paper.Lattice M)
    (hL:0<L)(hNM:N.val=L*M.val)
    (A:Finset (Paper.Lattice (N*2)))
    (hA:∀x∈A,physicalCompoundParent N M L cutN cutM x=p):
    A.card≤16*L^4:=by
  classical
  have hf : {x // x∈A} ↪ CompoundFiber N M L cutN cutM p := by
    refine ⟨fun x=>⟨x.val,?_⟩,?_⟩
    · have h:=hA x.val x.property
      funext μ
      have hh:=congrFun h μ
      rw [←site_apply M cutM ((siteEquiv M cutM).symm p) μ] at hh
      simp [physicalCompoundParent] at hh
      exact hh
    · intro x y h
      exact Subtype.ext (congrArg Subtype.val h)
  have hc:=Fintype.card_le_of_injective hf hf.injective
  simpa [compoundFiberCard N M L cutN cutM p hL hNM] using hc

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHardCrossingStartCap432
