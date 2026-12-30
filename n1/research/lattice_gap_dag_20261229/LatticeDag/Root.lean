import LatticeDag.PairConstant
import LatticeDag.PointProducts
import LatticeGap.Xi.Root
import Map.VacuumNonzero
import LatticeDag.Bounds
import LatticeDag.Charges
import LatticeDag.Energy
import LatticeDag.Energy.Family
import LatticeDag.Energy.Flux
import LatticeDag.Energy.Odd
import LatticeDag.Chessboard
import LatticeDag.Parity
import LatticeDag.Ring
import LatticeDag.Neutral.Root
import LatticeDag.SectorNodes
import LatticeDag.Mirror
import LatticeDag.OneCoupling
import LatticeDag.FreeLevel
import LatticeDag.Renorm
import LatticeDag.PlusName
import LatticeDag.Xi
import LatticeDag.XiPair
import LatticeDag.XiTransfer
import LatticeDag.Witness.Root
import LatticeDag.Ordered.Root

/-!
# `Final` from the leaves

`final_of_leaves` puts the glue of the other files together.

`P.limit` is one fixed choice of the limit theories, and all leaves are about this choice. `FieldNodes.Chosen` says that it is a
reconstructed theory whenever there is one. The reconstruction determines the Hilbert space, the fields, the rotations and the
derivatives. It does not determine the charges, the currents and the constants of `GoT.Theory`. So the leaves about charges
must not be asked of every choice: a choice with the charge zero would refute them. `Names` is the list of lattice fields that become
the currents and the variations, and `Named` says that `P.limit` has these names. `exists_named` gives such a `P.limit`, if the variations of null labels are null; `exists_chosen` does not.
The operators `Q, Q̄` and the numbers `a, r, r̄` are still free after `Named`: `exists_named` leaves `a = 0`. The leaves about the charges fix them.

The same holds for the other two parts of `P`. There is one renormalization `P.R`; `Derivatives`, `FreeLimitLevel`, `FieldEquations`,
`MassComparison` and the leaves about charges all speak of it. #1905 (`n1/research/one_renormalization_20261230`, Lemmas 1 and 2) makes such a map from the notes: the new labels of
each dimension are normalized at an own small scale, chosen before the selections. `OneMap.Renorm` lists the conditions on the map; `Conventions` and `LatticeParity` are then theorems. That the limit theories have all fields is one leaf, `Derivatives`.
And there is one trajectory `P.tr`: its couplings and periods must serve `Grid`, the zero vacuum energy and the leaves about `ξ` together.

The notes order the letters of each field; `Final` has plain polynomials. The six leaves of `Ordered.Leaves` are about the ordered fields `o` of the notes, and the leaf
`Ordered.ContactBounded` carries them to `P.R`, `D.R` (`Ordered.plain_of_ordered`). `OneMap.exists_levels`: the plain and the ordered map can be chosen together.
-/

open LatticeGap

namespace LatticeDag

/-- The leaves of `UniformBounds` for one renormalization, without `Conventions`, which is a theorem for a covariant renormalization. `translation` is about
the words without subtraction (`gridTranslation_of_raw`). The three estimates (`ReflectionPositive`, `FilledCells`, `MassComparison`) come from `Ordered.Leaves`. -/
structure BoundsLeaves {tr : Trajectory} (D : BoundsSplit.Notes tr) : Prop where
  grid : BoundsSplit.Grid D
  translation : BoundsSplit.GridTranslation D.raw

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

/-- The leaves about the ring relation, for one choice of the limit theories. -/
structure RingLeaves (P : Programme) : Prop where
  spins : Ring.SpinTable P
  square : Ring.SquareNotClosed P
  infinitesimal : Ring.InfinitesimalExact P
  euclidean : Ring.EuclideanExpansion P
  exact : Ring.NeutralExact P

/-- The leaves about the lattice limit that the reconstruction needs. `PointFunctions` and `Rotations` hold for zero vacuum energy: the notes first
show that it is zero for their trajectory. Here this is the choice of couplings and periods and the flux of the current, not the node `VacuumEnergyZero`,
because its proof uses these two leaves. -/
structure FieldLeaves (P : Programme) (E : FieldNodes.Euclid P) (D : BoundsSplit.Notes P.tr) (n : FieldNodes.Names) : Prop where
  points : Energy.Choice P.tr → Energy.BoxFlux P n → FieldNodes.PointFunctions P E
  trans : FieldNodes.Translations P E
  rot : Energy.Choice P.tr → Energy.BoxFlux P n → FieldNodes.Rotations P E
  der : FieldNodes.Derivatives P E
  refl : FieldNodes.ReflectionPositivity P E
  seam : BoundsSplit.SeamTranslation D.raw
  chess : FieldNodes.Chessboard P E

theorem FieldLeaves.lattice {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr} {n : FieldNodes.Names} (l : FieldLeaves P E D n)
    (choice : Energy.Choice P.tr) (box : Energy.BoxFlux P n) (many : FieldNodes.ManyFields D) : FieldNodes.LatticeLeaves P E D :=
  ⟨l.points choice box, l.trans, l.rot choice box, l.der, l.refl, l.seam, many, l.chess⟩

/-- The leaves about the constant `ξ`, for one choice of the limit theories. `SeparatedWords` and `EuclideanWard` come from `Ordered.Leaves`, `MassZero` from the comparison of the masses there. -/
structure XiLeaves (P : Programme) (E : FieldNodes.Euclid P) (X : Xi.Auxiliary P) : Prop where
  pair : Xi.TwistedPair X
  bound : Xi.PeriodicBound X
  limits : Xi.PeriodicLimits X
  loc : Xi.PeriodicLocal X E
  null : Xi.NullInP X
  same : Xi.SameExpansion X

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
    (bounds : BoundsLeaves D)
    {n : FieldNodes.Names} (leaves : FieldLeaves P E D n) (adjoint : FieldNodes.AdjointIsReflection E D) (closed : FieldNodes.ClosedLeaves)
    (free : FieldNodes.FreeLimitLevel P E) (equations : FieldNodes.FieldEquations P E)
    (v : VacuaLeaves)
    (constant : Xi.ConstantPair) (ward : Xi.LocalWard) (torus : Xi.TorusSum) (shell : Xi.ShellLimit)
    (chosen : FieldNodes.Chosen P E) (sectors : FieldNodes.SectorFreeLimit P)
    (choice : Energy.Choice P.tr) (named : FieldNodes.Named P n) (name : Xi.PlusName n) (oddNames : Energy.OddNames n) (flux : Energy.FluxFormula D n) (cons : Energy.ConservedBeside P n) (real : Energy.FluxAtRealTime)
    (wardReal : ChargeWitness.WardAtRealTime)
    (c : ChargeLeaves P) (r : RingLeaves P) (average : Ring.AverageClosed) (X : Xi.Auxiliary P) (x : XiLeaves P E X)
    (renorm : OneMap.Renorm X D) (o : Ordered.Fields P) (contact : Ordered.ContactBounded D o) (ordered : Ordered.Leaves X D E n o) : Final := by
  have plain := Ordered.plain_of_ordered renorm bounds.grid.pos contact ordered
  have b : BoundsSplit.Leaves P.R (BoundsSplit.tiedScalar P.R D) D :=
    ⟨bounds.grid, renorm.conventions, BoundsSplit.gridTranslation_of_raw bounds.translation renorm.shift.translation, plain.reflection, plain.filled, plain.mass⟩
  have box := Energy.boxFlux_of_formula b flux
  have words := plain.words choice box
  have fields := (leaves.lattice choice box plain.many).facts b renorm.shift.translation adjoint
  have parity := OneMap.parityOfLabels_of_covariant fields closed chosen words renorm.fields
  have odd := Energy.oddCurrents_of_conserved cons oddNames named parity words fields closed chosen
  have energy := Energy.vacuumEnergyZero_of_leaves choice named box odd real words fields closed chosen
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
  have cc := Charges.conserved_of_leaves fo lo lr su inj c.chiral c.variations
  have st := Charges.stressTranslates_of_leaves fo lo lr su mu inj
    (ChargeWitness.chargeWitness_of_ward fields closed chosen words odd cc wardReal plain.ward)
  have la : Ring.LabelAlgebra P := fun s e =>
    Ring.labelRules (c.scale s e).a_pos.ne' (c.algebra s e).antib (c.algebra s e).mixed (c.algebra s e).δb_der
      (c.spin s e).spin (c.spin s e).spinb
  have cu := Ring.curl_of_leaves _ fo lr su mu an inj la r.spins r.square
  have ro := Ring.rotations_of_leaves _ lr cu inj la r.infinitesimal
  have products := pointProducts_of_vacua fo lo lr v.point v.products
  have constantPair := PairConstant.pairConstant_of_leaves P fo c.scale c.algebra c.action c.chiral
  have sy := Xi.euclideanSymmetry_of_leaves fields closed chosen words plain.ward
    cc su inj mu cu r.exact c.spin c.action
  have xi := Xi.xi_of_lower X tie (Xi.clauses_of_nodes fo lo lr su mu an st cu ro) (Xi.pairLower_of_leaves x.pair)
    (Xi.periodicFunctional_of_leaves fields closed chosen words x.pair plain.massZero (OneMap.latticeParity_of_covariant X renorm.periodic parity) x.bound x.limits x.loc x.null x.same)
    (Xi.auxiliaryTransfer_of_leaves constant ward torus shell) (Xi.plus_of_name named name renorm.plus) sy Xi.Pair.twoPointIsXi
  obtain ⟨tr, R, w, hw, h⟩ := existence_with P (fun _ => True) (BoundsSplit.selection_of_leaves b)
    (Sectors.disintegration_of_leaves v.lorentz v.central v.fibres v.charges v.vacuum)
    (Sectors.sectorExpansion_of_leaves v.localization v.products v.point v.form)
    (Sectors.sectorContinuation_of_leaves v.smearing v.dense v.tube) (LatticeMap.vacuumNonzero _) tie
    (FieldNodes.nullFields_of_leaves fields closed chosen (FieldNodes.freeLimit_of_level fields.points fields.der fields.refl free)) fo energy lo lr su mu an st cu ro
    (Ring.expansion_of_leaves _ r.euclidean products)
    (Ring.ring_of_leaves _ fo lr su la mu cu inj constantPair r.exact
      (NeutralExp.neutralExpansion_of_leaves r.euclidean tie fo lr mu inj products constantPair) average) xi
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
  wardReal : ChargeWitness.WardAtRealTime
  average : Ring.AverageClosed

/-- The leaves about one programme, all for the same `P.tr`, `P.R` and `P.limit`. -/
structure ProgrammePart (P : Programme) (E : FieldNodes.Euclid P) (D : BoundsSplit.Notes P.tr)
    (X : Xi.Auxiliary P) (n : FieldNodes.Names) (o : Ordered.Fields P) : Prop where
  renorm : OneMap.Renorm X D
  contact : Ordered.ContactBounded D o
  ordered : Ordered.Leaves X D E n o
  bounds : BoundsLeaves D
  fields : FieldLeaves P E D n
  adjoint : FieldNodes.AdjointIsReflection E D
  free : FieldNodes.FreeLimitLevel P E
  equations : FieldNodes.FieldEquations P E
  chosen : FieldNodes.Chosen P E
  sectors : FieldNodes.SectorFreeLimit P
  named : FieldNodes.Named P n
  name : Xi.PlusName n
  oddNames : Energy.OddNames n
  flux : Energy.FluxFormula D n
  cons : Energy.ConservedBeside P n
  charges : ChargeLeaves P
  ring : RingLeaves P
  xi : XiLeaves P E X

/-- `Energy.Choice` does not depend on the gluino mass: it is about the partition functions at mass 0. -/
theorem choice_of_massless {tr tr' : Trajectory} (e : BoundsSplit.massless tr = BoundsSplit.massless tr') (h : Energy.Choice tr') : Energy.Choice tr :=
  have h' : Energy.Choice (BoundsSplit.massless tr') := ⟨h.ratio, h.energy⟩
  have k : Energy.Choice (BoundsSplit.massless tr) := e ▸ h'
  ⟨k.ratio, k.energy⟩

/-- **`Final` from a family of couplings.** `Energy.choice_of_leaves` fixes one coupling `δ` and the periods `p`. Every programme on this
trajectory, or on a thinner one, has `Energy.Choice`. So the leaves about the family replace the hypothesis `choice`. `S n` are further
conditions that hold for almost every coupling; the leaves about the programme may use them, `Choice` and the bound of the vacuum.
The programme has the spacings, periods and couplings of the family, but **its gluino mass is free**: `massless P.tr = massless (…)`. The notes choose the
residual mass `m = a ρ` after the allowed cutoffs are known, because the exponent and the ratio in `ρ` belong to the plateau of the cutoff
(`mass_gap_d01_vanishing_sea_mass_20261229/start.md` §2 (1); the plateaus: OA `overlap_schedule_common_dec26.md` §1), and so does
`XuGap.SelectedSector.Diagonal.trajectory` (#2004). `Choice` and `VacuumLower` are statements at mass 0, so they hold for every such mass. -/
theorem final_of_family {fam : CouplingFamily} {B : Energy.Boxes fam} (h : Energy.FamilyLeaves B) (cl : ClosedPart) {S : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict fam.I, S n δ)
    (rest : ∀ δ ∈ fam.I, (∀ n, S n δ) → ∀ (p : ℕ → ℕ) (hp : StrictMono p), Energy.Choice ((fam.tr δ).sub p B.c hp B.mono) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p B.c hp B.mono) (fun i N => B.w δ (p i) (B.c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'),
        BoundsSplit.massless P.tr = BoundsSplit.massless (((fam.tr δ).sub p B.c hp B.mono).sub p' c' hp' hc') ∧ ∃ E D X n o, ProgrammePart P E D X n o) : Final := by
  obtain ⟨δ, hδ, hS, p, hp, ch, lower⟩ := Energy.choice_of_leaves h cond
  obtain ⟨P, p', c', hp', hc', e, E, D, X, n, o, l⟩ := rest δ hδ hS p hp ch lower
  exact final_of_leaves P E D l.bounds l.fields l.adjoint cl.closed l.free l.equations cl.vacua cl.constant cl.ward cl.torus cl.shell l.chosen
    l.sectors (choice_of_massless e (ch.sub hp' hc')) l.named l.name l.oddNames l.flux l.cons cl.real cl.wardReal l.charges l.ring cl.average X l.xi l.renorm o l.contact l.ordered

/-- The closed leaves about the family of couplings. -/
structure FamilyClosed : Prop where
  flux : Energy.FluxNonneg
  moment : Energy.AnalyticMoment
  analysis : Energy.FamilyAnalysis

/-- **`Final` from all leaves.** As `final_of_family`, with the estimates of the notes on the finite lattices in place of the leaves about the limits `e`, `u`, `H`. The interval of
couplings is `[lo + C₁, hi]`. The leaves about the programme are asked for the trajectory along any sequence of cutoffs that has zero vacuum energy. -/
theorem final_of_core {fam : CouplingFamily} (S : Energy.Disk fam) {k K : ℕ} {C₁ : ℝ} (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi)
    (h : Energy.CoreLeaves S k K C₁) (f : FamilyClosed) (cl : ClosedPart) {G : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 hI).I, G n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 hI).I, (∀ n, G n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'),
        BoundsSplit.massless P.tr = BoundsSplit.massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧ ∃ E D X n o, ProgrammePart P E D X n o) : Final := by
  obtain ⟨B, w, l⟩ := Energy.familyLeaves_of_core S h0 hI h f.flux f.moment f.analysis
  exact final_of_family l cl cond fun δ hδ hG p hp ch lower => rest δ hδ hG p B.c hp B.mono ch (w ▸ lower)

end LatticeDag

#print axioms LatticeDag.final_of_leaves
#print axioms LatticeDag.final_of_family
#print axioms LatticeDag.final_of_core
