import LatticeDag.PairConstant
import LatticeDag.PointProducts
import LatticeGap.Xi.Root
import Map.VacuumNonzero
import LatticeDag.Bounds
import LatticeDag.Charges
import LatticeDag.Energy
import LatticeDag.Chessboard
import LatticeDag.Parity
import LatticeDag.Ring
import LatticeDag.SectorNodes
import LatticeDag.Mirror
import LatticeDag.OneCoupling
import LatticeDag.Prescriptions
import LatticeDag.Xi
import LatticeDag.XiPair
import LatticeDag.XiTransfer

/-!
# `Final` from the leaves

`final_of_leaves` puts the glue of the other files together.

`P.limit` is one fixed choice of the limit theories, and all leaves are about this choice. `FieldNodes.Chosen` says that it is a
reconstructed theory whenever there is one. The reconstruction determines the Hilbert space, the fields, the rotations and the
derivatives. It does not determine the charges, the currents and the constants of `GoT.Theory`. So the leaves about charges
must not be asked of every choice: a choice with the charge zero would refute them. `Names` is the list of lattice fields that become
the currents and the variations, and `Named` says that `P.limit` has these names. `exists_named` gives such a `P.limit`, if the variations of null labels are null; `exists_chosen` does not.
The operators `Q, Q̄` and the numbers `a, r, r̄` are still free after `Named`: `exists_named` leaves `a = 0`. The leaves about the charges fix them.

The same holds for the other two parts of `P`. There is one renormalization `P.R`; `Derivatives`, `FreeLimit`, `FieldEquations`,
`MassComparison` and the leaves about charges all speak of it. The notes write one prescription for each highest dimension. `OneMap.exists_one` makes one
map from them that commutes with reflections and parity. `OneMap.Renorm` is the choice of such a map; `Conventions` and `LatticeParity` are then theorems. And there is one trajectory `P.tr`:
its couplings and periods must serve `Grid`, the zero vacuum energy and the leaves about `ξ` together.
-/

open LatticeGap

namespace LatticeDag

/-- The leaves of `UniformBounds` for one renormalization, without `Conventions`, which is a theorem for a covariant renormalization. `translation` is about
the words without subtraction (`gridTranslation_of_raw`). The scalar of `P.R` in `mass` is no free choice: `tiedScalar` gives each single field the mean value it has in
the notes. -/
structure BoundsLeaves {tr : Trajectory} (R : Renormalization tr) (D : BoundsSplit.Notes tr) : Prop where
  grid : BoundsSplit.Grid D
  translation : BoundsSplit.GridTranslation D.raw
  reflection : BoundsSplit.ReflectionPositive D
  filled : BoundsSplit.FilledCells D
  mass : BoundsSplit.MassComparison R (BoundsSplit.tiedScalar R D) D

/-- The leaves about charges and currents, for one choice of the limit theories. -/
structure ChargeLeaves (P : Programme) : Prop where
  scale : Charges.ChargeScale P
  algebra : Charges.LabelAlgebra P
  spin : Charges.ChargeSpin P
  action : Charges.ChargeAction P
  chiral : Charges.ChiralLabels P
  variations : Charges.CurrentVariations P
  reflection : Charges.Reflection P
  decay : Charges.PowerDecay P
  log : Charges.LogLower P
  witness : Charges.ChargeWitness P

/-- The leaves about the ring relation, for one choice of the limit theories. -/
structure RingLeaves (P : Programme) : Prop where
  spins : Ring.SpinTable P
  square : Ring.SquareNotClosed P
  infinitesimal : Ring.InfinitesimalExact P
  euclidean : Ring.EuclideanExpansion P
  remainder : Ring.EnergyRemainder P
  exact : Ring.NeutralExact P
  neutral : Ring.NeutralExpansion P
  average : Ring.AverageClosed P

/-- The leaves about the constant `ξ`, for one choice of the limit theories. -/
structure XiLeaves (P : Programme) (E : FieldNodes.Euclid P) (X : Xi.Auxiliary P) : Prop where
  words : Xi.SeparatedWords P E
  ward : Xi.EuclideanWard P
  pair : Xi.TwistedPair X
  phi : Xi.PhiIsPlus P
  mass : Xi.MassZero X
  bound : Xi.PeriodicBound X
  limits : Xi.PeriodicLimits X
  loc : Xi.PeriodicLocal X E
  null : Xi.NullInP X
  same : Xi.SameExpansion X
  carried : Xi.PlusCarried X

/-- The leaves about an arbitrary theory and its vacua. They do not mention the lattice. -/
structure VacuaLeaves : Prop where
  lorentz : Sectors.LorentzFixed
  central : Sectors.CentralMeasure
  fibres : Sectors.SectorFibres
  charges : Sectors.SectorCharges
  vacuum : Sectors.SectorVacuum
  localization : Sectors.Localization
  products : Sectors.ProductsConverge
  point : Sectors.FieldAtPoint
  form : Sectors.LimitFormBounded
  smearing : Sectors.JointSmearing
  dense : Sectors.ProductsDense
  tube : Sectors.TubeFunction

/-- **`Final` from the leaves.** -/
theorem final_of_leaves (P : Programme) (E : FieldNodes.Euclid P)
    (D : BoundsSplit.Notes P.tr)
    (bounds : BoundsLeaves P.R D)
    (leaves : FieldNodes.LatticeLeaves P E D) (adjoint : FieldNodes.AdjointIsReflection E D) (closed : FieldNodes.ClosedLeaves)
    (free : FieldNodes.FreeLimit P E) (equations : FieldNodes.FieldEquations P E)
    (v : VacuaLeaves)
    (constant : Xi.ConstantPair) (ward : Xi.LocalWard) (torus : Xi.TorusSum) (shell : Xi.ShellLimit)
    (chosen : FieldNodes.Chosen P E) (sectors : FieldNodes.SectorFreeLimit P)
    (choice : Energy.Choice P.tr) (n : FieldNodes.Names) (named : FieldNodes.Named P n) (box : Energy.BoxFlux P n) (odd : Energy.OddCurrents P) (real : Energy.FluxAtRealTime)
    (c : ChargeLeaves P) (r : RingLeaves P) (X : Xi.Auxiliary P) (x : XiLeaves P E X)
    (renorm : OneMap.Renorm X D) : Final := by
  have b : BoundsSplit.Leaves P.R (BoundsSplit.tiedScalar P.R D) D :=
    ⟨bounds.grid, renorm.conventions, BoundsSplit.gridTranslation_of_raw bounds.translation renorm.shift.translation, bounds.reflection, bounds.filled, bounds.mass⟩
  have fields := leaves.facts b renorm.shift.translation adjoint
  have parity := OneMap.parityOfLabels_of_covariant fields closed chosen x.words renorm.fields
  have energy := Energy.vacuumEnergyZero_of_leaves choice named box odd real x.words fields closed chosen
  have tie := FieldNodes.tie_of_leaves fields closed chosen
  have fo := FieldNodes.fieldOperators_of_leaves fields closed chosen
  have lo := FieldNodes.gradedLocality_of_leaves fields closed chosen
  have lr := FieldNodes.lorentzRestored_of_leaves fields closed chosen
  have inj : Charges.MixtureInjective P := fun s _ => FieldNodes.mixtureInjective_of_leaves fields closed chosen s
  have su := Charges.supercharges_of_leaves fo lr c.scale c.algebra c.spin c.action
  have mi := Charges.mirrorAnomaly_of_leaves fo lo lr su inj c.algebra c.spin c.chiral c.variations c.reflection
  have mu := Charges.currentMultiplet_of_leaves fo lo lr su inj tie c.scale c.chiral c.variations c.reflection mi
    c.decay c.log
  have an := Charges.anomalyNonzero_of_leaves tie mi c.decay c.log
  have st := Charges.stressTranslates_of_leaves fo lo lr su mu inj c.witness
  have la : Ring.LabelAlgebra P := fun s e =>
    Ring.labelRules (c.scale s e).a_pos.ne' (c.algebra s e).antib (c.algebra s e).mixed (c.algebra s e).δb_der
      (c.spin s e).spin (c.spin s e).spinb
  have cu := Ring.curl_of_leaves _ fo lr su mu an la r.spins r.square
  have ro := Ring.rotations_of_leaves _ lr cu la r.infinitesimal
  have sy := Xi.euclideanSymmetry_of_leaves fields closed chosen x.words x.ward
    (Charges.conserved_of_leaves fo lo lr su inj c.chiral c.variations) su inj mu cu r.exact c.spin c.action
  have xi := Xi.xi_of_lower X tie (Xi.clauses_of_nodes fo lo lr su mu an st cu ro) (Xi.pairLower_of_leaves x.pair)
    (Xi.periodicFunctional_of_leaves fields closed chosen x.words x.pair x.mass (OneMap.latticeParity_of_covariant X renorm.periodic parity) x.bound x.limits x.loc x.null x.same x.carried)
    (Xi.auxiliaryTransfer_of_leaves constant ward torus shell) (Xi.plusField_of_leaves (OneMap.plusRenormalized_of_carries X renorm.plus) x.phi) sy Xi.Pair.twoPointIsXi
  obtain ⟨tr, R, w, hw, h⟩ := existence_with P (fun _ => True) (BoundsSplit.selection_of_leaves b)
    (Sectors.disintegration_of_leaves v.lorentz v.central v.fibres v.charges v.vacuum)
    (Sectors.sectorExpansion_of_leaves v.localization v.products v.point v.form)
    (Sectors.sectorContinuation_of_leaves v.smearing v.dense v.tube) (LatticeMap.vacuumNonzero _) tie
    (FieldNodes.nullFields_of_leaves fields closed chosen free) fo energy lo lr su mu an st cu ro
    (Ring.expansion_of_leaves _ r.euclidean r.remainder
      (pointProducts_of_vacua fo lo lr v.point v.products))
    (Ring.ring_of_leaves _ mu cu inj
      (PairConstant.pairConstant_of_leaves P fo c.scale c.algebra c.action c.chiral) r.exact r.neutral r.average) xi
    (FieldNodes.fieldsInSectors_of_leaves fields closed chosen equations sectors)
    fun _ _ _ _ => Filter.Eventually.of_forall fun _ => trivial
  exact final_of_existence ⟨tr, R, w, hw, h.mono fun _ h => h.1⟩

/-- The leaves that do not mention the lattice. -/
structure ClosedPart : Prop where
  closed : FieldNodes.ClosedLeaves
  vacua : VacuaLeaves
  constant : Xi.ConstantPair
  ward : Xi.LocalWard
  torus : Xi.TorusSum
  shell : Xi.ShellLimit
  real : Energy.FluxAtRealTime

/-- The leaves about one programme, all for the same `P.tr`, `P.R` and `P.limit`. -/
structure ProgrammePart (P : Programme) (E : FieldNodes.Euclid P) (D : BoundsSplit.Notes P.tr)
    (X : Xi.Auxiliary P) (n : FieldNodes.Names) : Prop where
  renorm : OneMap.Renorm X D
  bounds : BoundsLeaves P.R D
  fields : FieldNodes.LatticeLeaves P E D
  adjoint : FieldNodes.AdjointIsReflection E D
  free : FieldNodes.FreeLimit P E
  equations : FieldNodes.FieldEquations P E
  chosen : FieldNodes.Chosen P E
  sectors : FieldNodes.SectorFreeLimit P
  named : FieldNodes.Named P n
  box : Energy.BoxFlux P n
  odd : Energy.OddCurrents P
  charges : ChargeLeaves P
  ring : RingLeaves P
  xi : XiLeaves P E X

/-- **`Final` from a family of couplings.** `Energy.choice_of_leaves` fixes one coupling `δ` and the periods `p`. Every programme on this
trajectory, or on a thinner one, has `Energy.Choice`. So the leaves about the family replace the hypothesis `choice`. `S n` are further
conditions that hold for almost every coupling; the leaves about the programme may use them, `Choice` and the bound of the vacuum. -/
theorem final_of_family {fam : CouplingFamily} {B : Energy.Boxes fam} (h : Energy.FamilyLeaves B) (cl : ClosedPart) {S : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict fam.I, S n δ)
    (rest : ∀ δ ∈ fam.I, (∀ n, S n δ) → ∀ (p : ℕ → ℕ) (hp : StrictMono p), Energy.Choice ((fam.tr δ).sub p B.c hp B.mono) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p B.c hp B.mono) (fun i N => B.w δ (p i) (B.c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'),
        P.tr = ((fam.tr δ).sub p B.c hp B.mono).sub p' c' hp' hc' ∧ ∃ E D X n, ProgrammePart P E D X n) : Final := by
  obtain ⟨δ, hδ, hS, p, hp, ch, lower⟩ := Energy.choice_of_leaves h cond
  obtain ⟨P, p', c', hp', hc', e, E, D, X, n, l⟩ := rest δ hδ hS p hp ch lower
  exact final_of_leaves P E D l.bounds l.fields l.adjoint cl.closed l.free l.equations cl.vacua cl.constant cl.ward cl.torus cl.shell l.chosen
    l.sectors (e ▸ ch.sub hp' hc') n l.named l.box l.odd cl.real l.charges l.ring X l.xi l.renorm

end LatticeDag

#print axioms LatticeDag.final_of_leaves
