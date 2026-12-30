import AeoRead

/-!
# The zero-mass family is fixed before selecting couplings
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

open LatticeGap.Xi LatticeDag.NameList LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem strict_interval : StrictFinalClaim := by
  intro fam h
  obtain ⟨g,i,j,e⟩ := extend_family fam (fun δ => massless (fam.tr δ)) (fun _ => rfl)
  have q : ∀ᵐ δ ∂volume.restrict g.I, Thinning OnGrid (g.tr δ) := by
    have d : g.I = fam.I := by rw [CouplingFamily.I,i,j]
    rw [d,e]
    exact h
  refine ⟨⟨g,i,j,fun δ => congrFun e δ,q⟩,?_⟩
  have zz : volume.restrict fam.I ≠ 0 := by
    simp [Measure.restrict_eq_zero,Real.volume_Icc,fam.lt]
  letI : NeBot (ae (volume.restrict fam.I)) := ae_neBot.2 zz
  obtain ⟨δ,p,c,hp,hc,R,v,b,k⟩ := Filter.Eventually.exists h
  have z : FinalMassless :=
    ⟨_,R,v,fun _ _ => rfl,b,k.mono fun _ a => a.2.2.2⟩
  refine ⟨z,⟨g,?_⟩,⟨_,R,v,b,k.mono fun _ a => ⟨a.2.1,a.2.2.1⟩⟩,z.final⟩
  filter_upwards [q] with x a
  obtain ⟨i,j,hi,hj,U,y,w,t⟩ := a
  exact ⟨i,j,hi,hj,U,y,w,t.mono fun _ r => r.2.2.2⟩

#print axioms SourcedLimits.strict_interval
end SourcedLimits
