import SfrAll

/-!
# Building all lattice facts before the scaling estimates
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

open LatticeDag.Construct

theorem sector_lattice (g : Grid D) (r : OneMap.Renorm X D) (m : ListConditions n)
    (c : Ordered.Contact D o) (a : Ordered.MassComparisonO o.R o.z (o.notes D))
    (h : SectorInputs P op D X n o) : SmallLattice P op D X n o :=
  small_lattice g (with_kernel_family g
    ⟨r,m,c,h.filledCells,h.reflectionPositive,h.manyFields,a,h.wordRotation,
      h.fluxFormula,h.wardBeside,h.twistedPair,h.periodicEstimate⟩)

theorem facts_before_scaling (choice : Energy.Choice P.tr) (g : Grid D)
    (l : SmallLattice P op D X n o) (h : SectorInputs P op D X n o) :
    Nonempty (Selection P.R) ∧ ∃ G, LatticeOpen.Words P op o G ∧
      LatticeFacts P ⟨opsOf op,G⟩ := by
  have d := supply_mesh (lattice_data choice g l)
  obtain ⟨b,m,u⟩ := torus d
  have t := near_of_ordered l.renorm l.contact l.many l.mass
  obtain ⟨G,w,a,c⟩ := words_of_rotation (fun s => (op s).ops) l.renorm.fields
    (wordRotation_of_ordered t d.turns) d.kernel
  have e : LatticeOpen.Words P op o G := ⟨separatedWordsO t w,a⟩
  have r := h.rotationsOnLabels G e choice (box_flux g l)
  have v := adjoint_ops op G (l.renorm.reflection 0)
  have θ : ∀ V, D.θ 0 (Symmetry.lpar V) = Symmetry.lpar (D.θ 0 V) := fun V => by
    rw [l.renorm.reflection,l.renorm.reflection,Symmetry.lrefl_lpar]
  have pt := pointFunctions w a l.renorm.fields r.full_turn
  have tr := translations b d.mesh pt
  have rot := rotations_of_labels b d.mesh θ pt v c r
  have refl := reflectionPositivity b u d.mesh v pt rot
  exact ⟨selection_of_leaves b,G,e,
    facts b l.renorm.shift.translation v pt tr rot (h.derivatives G e) refl m⟩

#print axioms SourcedLimits.sector_lattice
#print axioms SourcedLimits.facts_before_scaling
end SourcedLimits
