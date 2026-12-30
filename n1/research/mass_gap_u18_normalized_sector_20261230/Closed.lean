import PhysicalSector.SourceRank
import PhysicalSector.FreeRank
import PhysicalSector.Smeared
import PhysicalSector.Windows
import PhysicalSector.Periodic
import LatticeDag.Root
import WardReal.Leaf
import Recon.Proof.AverageClosed
import MassLift.Seven
import MassLift.Limits
import Board.Final
import LatticeMove.Seam
import RealFlux.Leaf
import Recon.Proof.Built
import Recon.Proof.LorentzFixed
import Recon.Proof.CentralMeasure
import Recon.Proof.SectorFibres
import Recon.Proof.TubeFunction
import OneVacuum.Leaf
import SectorCharge.Leaf
import SectorRoot.Leaf
import PointForm.Field
import PointForm.Product
import LimitForm.Leaf
import SchwartzKernel.Leaves
import Shell.Node

/-! Assemble the merged mathematical leaves and the residual-mass proof
on a single instance of the lattice graph. -/

noncomputable section
open GoT LatticeGap LatticeDag MeasureTheory
open LatticeGap.Xi (Auxiliary)
namespace PhysicalSector

theorem vacua_leaves : VacuaLeaves :=
  ⟨Recon.lorentzFixed, Recon.centralMeasure, Recon.sectorFibres, SectorCharge.sectorCharges,
   OneVacuum.sectorVacuum, SectorRoot.localization, PointForm.productsConverge,
   PointForm.fieldAtPoint, LimitForm.limitFormBounded, SchwartzKernel.jointSmearing,
   SchwartzKernel.productsDense, Recon.tubeFunction⟩

theorem split : Disintegration :=
  Sectors.disintegration_of_leaves vacua_leaves.lorentz vacua_leaves.central vacua_leaves.fibres
    vacua_leaves.charges vacua_leaves.vacuum

theorem expansions : SectorExpansion :=
  Sectors.sectorExpansion_of_leaves vacua_leaves.localization vacua_leaves.products
    vacua_leaves.point vacua_leaves.form

theorem continuation : SectorContinuation :=
  Sectors.sectorContinuation_of_leaves vacua_leaves.smearing vacua_leaves.dense vacua_leaves.tube

/-- Tests on the mixture or directly on the lattice before choosing a component. -/
def MixedTests (P : Programme) (E : FieldNodes.Euclid P) : Prop :=
  ∀ s, MixedRank (E.G s) (E.o s) ∨ SmearedRank s.S (E.o s) ∨
    SourceRank (P.R.sub s.p s.c s.hp s.hc) (E.o s)

/-- Construction inputs at one choice of fields and trajectory.
The uniform ordered estimates and contact comparison are kept explicit. -/
structure Inputs (P : Programme) (E : FieldNodes.Euclid P) (D : BoundsSplit.Notes P.tr)
    (X : Auxiliary P) (n : FieldNodes.Names) (o : Ordered.Fields P) : Prop where
  choice : Energy.Choice P.tr
  renorm : OneMap.Renorm X D
  contact : Ordered.Contact D o
  ordered : Ordered.Leaves X D E n o
  grid : BoundsSplit.Grid D
  points : Energy.Choice P.tr → Energy.BoxFlux P n → FieldNodes.PointFunctions P E
  translations : FieldNodes.Translations P E
  rotations : Energy.Choice P.tr → Energy.BoxFlux P n → FieldNodes.Rotations P E
  derivatives : FieldNodes.Derivatives P E
  positivity : FieldNodes.ReflectionPositivity P E
  adjoint : FieldNodes.AdjointIsReflection E D
  rank : MixedTests P E ∨ FieldNodes.SectorFreeLimit P
  frames : ∀ s : Selection P.R, Nonempty (RingSplit.Frame RingSplit.FreeModel.freeM (P.limit s).T)
  chosen : FieldNodes.Chosen P E
  named : FieldNodes.Named P n
  name : LatticeDag.Xi.PlusName n
  oddNames : Energy.OddNames n
  flux : Energy.FluxFormula D n
  cons : Energy.ConservedBeside P n
  charges : ChargeLeaves P
  ring : RingLeaves P
  bound : LatticeDag.Xi.PeriodicBound X
  loc : LatticeDag.Xi.PeriodicLocal X E
  null : LatticeDag.Xi.NullInP X
  same : LatticeDag.Xi.SameExpansion X

variable {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}

theorem plain (h : Inputs P E D X n o) : Ordered.PlainLeaves X D E n :=
  Ordered.plain_of_ordered h.renorm h.grid.pos h.contact h.ordered

theorem bounds (h : Inputs P E D X n o) :
    BoundsSplit.Leaves P.R (BoundsSplit.tiedScalar P.R D) D :=
  ⟨h.grid, h.renorm.conventions,
    BoundsSplit.gridTranslation_of_raw (LatticeMove.gridTranslation_raw D h.grid)
      h.renorm.shift.translation, (plain h).reflection, (plain h).filled, (plain h).mass⟩

theorem selection (h : Inputs P E D X n o) (w : PairWindows X) :
    ∃ s : Selection P.R, PairAt X s :=
  select_windows (BoundsSplit.fixedPeriodBound_of_leaves (bounds h))
    (BoundsSplit.limitBound_of_leaves (bounds h)) w

theorem lattice_facts (h : Inputs P E D X n o) : FieldNodes.LatticeFacts P E := by
  have box := Energy.boxFlux_of_formula (bounds h) h.flux
  have l : FieldNodes.LatticeLeaves P E D :=
    ⟨h.points h.choice box, h.translations, h.rotations h.choice box, h.derivatives,
      h.positivity, LatticeMove.seamTranslation_raw D h.grid, (plain h).many, Board.chessboard P E⟩
  exact l.facts (bounds h) h.renorm.shift.translation h.adjoint

theorem field_equations (h : Inputs P E D X n o) : FieldNodes.FieldEquations P E := by
  intro s k
  obtain ⟨F⟩ := h.frames s
  exact (frame_equations (Recon.builtLattice P E (lattice_facts h) h.chosen s) F k).mpr
    (free_rank_all k)

/-- No extra compactness assumption for periodic words. -/
theorem periodic_limits (h : Inputs P E D X n o) : LatticeDag.Xi.PeriodicLimits X :=
  MassLift.periodicLimits (bounds h) h.bound

/-- The mixed tests can be evaluated before disintegrating. The equality
of ranks is stronger than the inequality in the limit statement. -/
theorem sector_rank (h : Inputs P E D X n o) (rk : MixedTests P E) (s : Selection P.R)
    (op : Operators (P.limit s).T) (d : Decomposition (P.limit s).T) (hd : Decomposes d) :
    (∀ k, Module.finrank ℂ ↥(LinearMap.ker (P.limit s).read ⊓ Label.dim k) =
      Module.finrank ℂ ↥(freeNull ⊓ Label.dim k)) ∧
    ∀ᵐ a ∂d.μ, stationary (P.limit s) (d.F a) = LinearMap.ker (P.limit s).read ∧
      NoNumber (d.F a).theory ∧ FieldInjective (d.F a).theory := by
  have b := Recon.builtLattice P E (lattice_facts h) h.chosen s
  obtain ⟨G, con, avg⟩ := before_average b op hd continuation
  rcases rk s with sharp | smear | source
  · exact faithful b op hd con sharp (field_equations h s)
  · exact faithful_of_ranks b hd (smeared_rank_ae b hd con avg smear) (field_equations h s)
  have f := lattice_facts h
  have test := source.smeared s.limit (f.points s) (f.refl s) (f.der s) b hd con avg
  exact faithful_of_ranks b hd (smeared_rank_ae b hd con avg test) (field_equations h s)

theorem physical_nodes (h : Inputs P E D X n o) :
    P.VacuumEnergyZero ∧ P.NullFields ∧ P.FieldsInSectors ∧ P.Expansion ∧ P.Ring ∧
    LatticeDag.Xi.PeriodicFunctionalTiny X ∧ LatticeGap.Xi.EuclideanSymmetry P ∧
    ∀ s, EnergyZero (P.limit s).T →
      LabelClauses (P.limit s).T ∧ Operators (P.limit s).T := by
  have fields := lattice_facts h
  have closed := Recon.closedLeaves
  have box := Energy.boxFlux_of_formula (bounds h) h.flux
  have words := (plain h).words h.choice box
  have parity := OneMap.parityOfLabels_of_covariant fields closed h.chosen words h.renorm.fields
  have odd := Energy.oddCurrents_of_conserved h.cons h.oddNames h.named parity words fields closed h.chosen
  obtain ⟨tie, fo, lo, lr⟩ := Recon.latticeNodes P E fields h.chosen
  have c := h.charges
  have r := h.ring
  have inj : LatticeDag.Charges.MixtureInjective P := fun s _ =>
    FieldNodes.mixtureInjective_of_leaves fields closed h.chosen s
  have su := LatticeDag.Charges.supercharges_of_leaves fo lr c.scale c.algebra c.spin c.action
  have mi := LatticeDag.Charges.mirrorAnomaly_of_leaves fo lo lr su inj c.algebra c.spin
    c.chiral c.variations c.reflection
  have mu := LatticeDag.Charges.currentMultiplet_of_leaves fo lo lr su inj tie c.scale
    c.chiral c.variations c.reflection mi c.decay c.log
  have an := LatticeDag.Charges.anomalyNonzero_of_leaves tie mi c.decay c.log
  have cc := LatticeDag.Charges.conserved_of_leaves fo lo lr su inj c.chiral c.variations
  have st := LatticeDag.Charges.stressTranslates_of_leaves fo lo lr su mu inj
    (ChargeWitness.chargeWitness_of_ward fields closed h.chosen words odd cc WardReal.wardAtRealTime (plain h).ward)
  have la : Ring.LabelAlgebra P := fun s e =>
    Ring.labelRules (c.scale s e).a_pos.ne' (c.algebra s e).antib (c.algebra s e).mixed
      (c.algebra s e).δb_der (c.spin s e).spin (c.spin s e).spinb
  have cu := Ring.curl_of_leaves _ fo lr su mu an inj la r.spins r.square
  have ro := Ring.rotations_of_leaves _ lr cu inj la r.infinitesimal
  have products := pointProducts_of_vacua fo lo lr vacua_leaves.point vacua_leaves.products
  have cp := PairConstant.pairConstant_of_leaves P fo c.scale c.algebra c.action c.chiral
  have sy := LatticeDag.Xi.euclideanSymmetry_of_leaves fields closed h.chosen words (plain h).ward
    cc su inj mu cu r.exact c.spin c.action
  have per := periodic_functional fields closed h.chosen words
    (plain h).massZero (OneMap.latticeParity_of_covariant X h.renorm.periodic parity)
    h.bound (periodic_limits h) h.loc h.null h.same
  have en := Energy.vacuumEnergyZero_of_leaves h.choice h.named box odd RealFlux.fluxAtRealTime
    words fields closed h.chosen
  have clauses := LatticeGap.Xi.clauses_of_nodes fo lo lr su mu an st cu ro
  have ranks : P.NullFields ∧ P.FieldsInSectors := by
    rcases h.rank with rk | sf
    · constructor
      · intro s k
        obtain ⟨l, op⟩ := clauses s (en s)
        obtain ⟨d, hd⟩ := split _ l.spaces l.rotations l.charges op
        exact ((sector_rank h rk s op d hd).1 k).le
      exact fun s e d hd => (sector_rank h rk s (clauses s e).2 d hd).2.mono fun _ r => r.2
    exact ⟨mixed_nullity en split clauses sf,
      FieldNodes.fieldsInSectors_of_leaves fields closed h.chosen (field_equations h) sf⟩
  obtain ⟨nl, sf⟩ := ranks
  exact ⟨en, nl, sf,
    Ring.expansion_of_leaves _ r.euclidean products,
    Ring.ring_of_leaves _ fo lr su la mu cu inj cp r.exact
      (NeutralExp.neutralExpansion_of_leaves r.euclidean tie fo lr mu inj products cp) Recon.averageClosed,
    per, sy, clauses⟩

#print axioms PhysicalSector.vacua_leaves
#print axioms PhysicalSector.split
#print axioms PhysicalSector.expansions
#print axioms PhysicalSector.continuation
#print axioms PhysicalSector.MixedTests
#print axioms PhysicalSector.Inputs
#print axioms PhysicalSector.plain
#print axioms PhysicalSector.bounds
#print axioms PhysicalSector.selection
#print axioms PhysicalSector.lattice_facts
#print axioms PhysicalSector.field_equations
#print axioms PhysicalSector.periodic_limits
#print axioms PhysicalSector.sector_rank
#print axioms PhysicalSector.physical_nodes
end PhysicalSector
