import LatticeOpen.Final
import PhysicalSector.Exact
import PhysicalSector.Cells
import XuGap.FilledLeaf
import Recon.Proof.OrderedKernel
import LatticeDag.Split.Root
import Recon.Proof.LatticeTranslation
import Recon.Proof.TorusTranslation
import Recon.Proof.FreeFacts
import Recon.Proof.ScalarStep
import Recon.Proof.RegularKernel
import Recon.Proof.ChargesFromLabels
import Recon.Proof.SmallCluster
import Recon.Proof.OuterDecayHalf
import Recon.Proof.TotalFromCharge
import Recon.Proof.LinearDilation

/-! Specialization of LatticeDag.Split.Root with the charge and dilation proofs. Use its
reconstruction from words, the proved translation, charge, ring and
clustering results, and only the half Ward identities. Derive the square
condition from the frame without using the curl identity. Keep the
rank and interaction tests on the mixture. -/
noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi Function LatticeDag
open LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct
open LatticeDag.RingSplit.FreeModel (freeM)
namespace PhysicalSector

variable {P : Programme}

theorem small_closed : SmallClosed :=
  ⟨Recon.freeFacts, Recon.scalarStep, Recon.regularKernel, Recon.chargesFromLabels,
    Recon.totalFromCharge, Recon.linearDilation⟩

/-- The conditions and leaves on words. No limit theory occurs. -/
structure WordData (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- choices
  renorm : OneMap.Renorm X D
  list : ListConditions n
  -- words on the large torus
  contact : Ordered.Contact D o
  reflection : Ordered.ReflectionPositiveO (o.notes D)
  many : Ordered.ManyFieldsO (o.notes D)
  mass : Ordered.MassComparisonO o.R o.z (o.notes D)
  rotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P o.R (opsOf op)
  flux : Energy.FluxFormulaHalf D n
  ward : Ordered.WardBesideHalf P o.R n
  -- the small torus
  pair : PairWindows X
  periodic : PeriodicEstimate X

/-- The leaves on the functions `E.G`. No limit theory occurs. -/
structure PointData (P : Programme) (E : Euclid P) (n : Names) : Prop where
  labels : Energy.Choice P.tr → Energy.BoxFlux P n → RotationsOnLabels E
  der : Derivatives P E

/-- The leaves on the limit theories `P.limit`. -/
structure LimitData (P : Programme) (E : Euclid P) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- the small torus
  loc : PeriodicDerivative X E
  null : Xi.NullInP X
  same : Xi.SameExpansion X
  -- charges
  stress : WardLabels.StressWard P
  spin : CurrentSpinHalf P
  square : RSquareHalf P
  half : Action.HalfMultiplet P
  running : Decay.RunningWitness P
  -- the ring relation
  charge : RingSplit.LatticeCharge X E n
  frame : RingSplit.ShortDistanceFrame freeM P
  expand : RingSplit.ExpansionBound P

/-- `P.limit` is not used in `WordData`. -/
theorem WordData.withLimit {op : Selection P.R → Moves} {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P} (h : WordData P op D X n o)
    (l : Selection P.R → Mixture) : WordData (NameList.withLimit P l) op D (auxOf X l) n (fieldsOf o l) :=
  { renorm := renorm_withLimit h.renorm l, list := h.list, contact := ⟨h.contact.massive, h.contact.zero⟩, reflection := h.reflection, many := h.many
    mass := h.mass, rotation := h.rotation, flux := h.flux, ward := h.ward, pair := h.pair, periodic := h.periodic }

/-- `P.limit` is not used in `PointData`. -/
theorem PointData.withLimit {E : Euclid P} {n : Names} (h : PointData P E n) (l : Selection P.R → Mixture) :
    PointData (NameList.withLimit P l) ⟨E.o, E.G⟩ n :=
  { labels := fun c b => ⟨(h.labels c b).full_turn, (h.labels c b).reflected⟩, der := h.der }

/-! ## The functions -/

/-- The functions `G` of the words, and all facts about them. -/
theorem functions_of_words {op : Selection P.R → Moves} {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P} (choice : Energy.Choice P.tr)
    (g : Grid D) (l : WordData P op D X n o)
    (filled : Ordered.FilledCellsO (o.notes D)) :
    ∃ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ ∧ SmoothPoints (P := P) ⟨opsOf op, G⟩ ∧ (PointData P ⟨opsOf op, G⟩ n → LatticeFacts P ⟨opsOf op, G⟩) := by
  have b := bounds_of_ordered l.renorm ⟨g, LatticeMove.gridTranslation_raw D g⟩ l.contact filled l.reflection l.mass
  have box := Energy.boxFlux_of_formula b (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
  have near := near_of_ordered l.renorm l.contact l.many l.mass
  have hs : SeamTranslation D := seamTranslation_of_raw g (LatticeMove.seamTranslation_raw D g) l.renorm.shift.translation
  have turn := wordRotation_of_ordered near (l.rotation choice box)
  have smooth := Recon.orderedKernel b hs (Recon.latticeTranslation P.R) turn
  obtain ⟨G, sw, sm, co⟩ := words_of_rotation (opsOf op) l.renorm.fields turn smooth
  refine ⟨G, separatedWordsO near sw, sm, fun p => ?_⟩
  have hC := l.renorm.conventions
  have many : ManyFields D := Ordered.manyFields_of_ordered (D := o.notes D) (fun i N V => (hC.linear i N V).map_zero) l.contact.zero l.many
  have hθ : ∀ V, D.θ 0 (Symmetry.lpar V) = Symmetry.lpar (D.θ 0 V) := fun V => by
    rw [l.renorm.reflection, l.renorm.reflection, Symmetry.lrefl_lpar]
  have adj := adjoint_ops op G (l.renorm.reflection 0)
  have q := p.labels choice box
  have pt := pointFunctions sw sm l.renorm.fields q.full_turn
  have tr := translations b (Recon.latticeTranslation P.R) pt
  have rot := rotations_of_labels b (Recon.latticeTranslation P.R) hθ pt adj co q
  have refl := reflectionPositivity b hs (Recon.latticeTranslation P.R) adj pt rot
  exact LatticeLeaves.facts ⟨pt, tr, rot, p.der, refl, (LatticeMove.seamTranslation_raw D g), many, Board.chessboard P _⟩ b l.renorm.shift.translation adj

/-- **The limit theories**, from leaves that do not mention them. -/
theorem limits_of_words {op : Selection P.R → Moves} {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P} (choice : Energy.Choice P.tr)
    (g : Grid D) (l : WordData P op D X n o)
    (filled : Ordered.FilledCellsO (o.notes D)) {G : Selection P.R → Points} (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩) (p : PointData P ⟨opsOf op, G⟩ n) (f : LatticeFacts P ⟨opsOf op, G⟩) :
    ∃ t : Selection P.R → Mixture, Chosen (withLimit P t) ⟨opsOf op, G⟩ ∧ Named (withLimit P t) n ∧ Action.Supplied (withLimit P t) :=
  have c := Recon.closedLeaves
  have built : ∀ s : Selection P.R, ∃ M, Built s.S (G s) (opsOf op s) M := fun s =>
    built_of_leaves c.space c.poincare c.fields c.covariant c.tube c.swap ⟨f.points s, f.trans s, f.rot s, f.der s, f.refl s, f.bound s⟩
  exists_limits (E := ⟨opsOf op, G⟩) built (fun _ => rfl)
    (p.labels choice (Energy.boxFlux_of_formula (bounds_of_ordered l.renorm ⟨g, LatticeMove.gridTranslation_raw D g⟩ l.contact filled l.reflection l.mass) (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux))).full_turn
    l.list.mirror (Ordered.descends_of_half sw f built l.ward)

theorem inputs_of_facts {op : Selection P.R → Moves} {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P} (choice : Energy.Choice P.tr)
    (g : Grid D) (l : WordData P op D X n o)
    (filled : Ordered.FilledCellsO (o.notes D)) {G : Selection P.R → Points} (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (p : PointData P ⟨opsOf op, G⟩ n) (fields : LatticeFacts P ⟨opsOf op, G⟩) (chosen : Chosen P ⟨opsOf op, G⟩) (named : Named P n) (supplied : Action.Supplied P)
    (rk : MixedTests P ⟨opsOf op, G⟩ ∨ SectorFreeLimit P)
    (t : LimitData P ⟨opsOf op, G⟩ X n o) : Inputs P ⟨opsOf op, G⟩ D X n o := by
  have b := bounds_of_ordered l.renorm ⟨g, LatticeMove.gridTranslation_raw D g⟩ l.contact filled l.reflection l.mass
  have adj := adjoint_ops op G (l.renorm.reflection 0)
  have box := Energy.boxFlux_of_formula b (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
  -- the halves for `J̄`
  have pa := (p.labels choice box).full_turn
  have ward := Ordered.wardBeside_of_half sw fields (built fields Recon.closedLeaves chosen) (fun _ => rfl) pa l.list.mirror l.list.odd l.ward
  have half := Recon.outerDecayHalf sw fields (built fields Recon.closedLeaves chosen) (fun _ => rfl)
    pa named l.list.mirror l.list.odd l.ward
  have outer := Ordered.outerDecay_of_half sw fields (built fields Recon.closedLeaves chosen) (fun _ => rfl) pa l.list.mirror l.list.odd half
  have ordered : Ordered.Leaves X D ⟨opsOf op, G⟩ n o := ⟨filled, l.reflection, l.many, l.mass, fun _ _ => sw, Ordered.euclideanWardO_of_ward named ward outer⟩
  have plain := Ordered.plain_of_ordered l.renorm g.pos l.contact ordered
  have words := plain.words choice box
  have parity := OneMap.parityOfLabels_of_covariant fields Recon.closedLeaves chosen words l.renorm.fields
  have cons := Ordered.conservedBeside_of_ward (near_of_ordered l.renorm l.contact l.many l.mass) ward
  have odd := Energy.oddCurrents_of_conserved cons l.list.odd named parity words fields Recon.closedLeaves chosen
  have act := LatticeOpen.chargesAct (P := P) (E := ⟨opsOf op, G⟩) fields Recon.closedLeaves chosen small_closed.facts t.frame
  have core : CoreLeaves P n := ⟨l.list.dims, l.list.mirror.toMirrorNames, supplied, t.stress, t.spin, t.square, t.half, act, Recon.smallCluster fields chosen words t.expand, t.running⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := chargeLeaves_of_core fields Recon.closedLeaves chosen adj l.renorm words odd plain.ward WardReal.wardAtRealTime named small_closed.charges small_closed.total small_closed.dilation parity t.expand core
  have c : ChargeLeaves P := ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
  have tie := tie_of_leaves fields Recon.closedLeaves chosen
  have fo := fieldOperators_of_leaves fields Recon.closedLeaves chosen
  have lo := gradedLocality_of_leaves fields Recon.closedLeaves chosen
  have lr := lorentzRestored_of_leaves fields Recon.closedLeaves chosen
  have en := Energy.vacuumEnergyZero_of_leaves choice named box odd RealFlux.fluxAtRealTime
    words fields Recon.closedLeaves chosen
  have frames (s : Selection P.R) : Nonempty (RingSplit.Frame freeM (P.limit s).T) := by
    obtain ⟨F,_⟩ := t.frame s (en s) (lr s (en s)).1
    exact ⟨F⟩
  have notClosed := LatticeOpen.square_of_frame (P := P) (E := ⟨opsOf op, G⟩)
    fields chosen named l.list.dims t.frame
  have inj : Charges.MixtureInjective P := fun s _ => mixtureInjective_of_leaves fields Recon.closedLeaves chosen s
  have su := Charges.supercharges_of_leaves fo lr c.scale c.algebra c.spin c.action
  have mi := Charges.mirrorAnomaly_of_leaves fo lo lr su inj c.algebra c.spin c.chiral c.variations c.reflection
  have mu := Charges.currentMultiplet_of_leaves fo lo lr su inj tie c.scale c.chiral c.variations c.reflection mi c.decay c.log
  have an := Charges.anomalyNonzero_of_leaves tie mi c.decay c.log
  have la : Ring.LabelAlgebra P := fun s e =>
    Ring.labelRules (c.scale s e).a_pos.ne' (c.algebra s e).antib (c.algebra s e).mixed (c.algebra s e).δb_der (c.spin s e).spin (c.spin s e).spinb
  have r := RingSplit.ringLeaves t.frame small_closed.facts small_closed.scalar notClosed t.charge plain.massZero t.expand small_closed.kernel fields Recon.closedLeaves chosen words named plain.ward fo lr su mu an la
  exact {
    choice := choice, renorm := l.renorm, contact := l.contact, ordered := ordered, grid := g
    points := fun _ _ => fields.points, translations := fields.trans, rotations := fun _ _ => fields.rot
    derivatives := p.der, positivity := fields.refl, adjoint := adj, rank := rk, frames := frames
    chosen := chosen, named := named, name := l.list.name, oddNames := l.list.odd, flux := (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
    cons := cons, charges := c, ring := r, bound := periodicBound l.periodic
    loc := periodicLocal l.periodic (Recon.torusTranslation X) t.loc, null := t.null, same := t.same }

/-- The leaves about the functions `G` of the words, and then about every choice of the limit theories. `G` is determined at pairwise different points (`points_unique`).
Without `SmoothPoints`, which is proved, the statement would be false (`not_derivatives`). -/
structure Estimates (P : Programme) (op : Selection P.R → Moves) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  points : ∀ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ → SmoothPoints (P := P) ⟨opsOf op, G⟩ → PointData P ⟨opsOf op, G⟩ n
  limit : ∀ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ → SmoothPoints (P := P) ⟨opsOf op, G⟩ → ∀ t : Selection P.R → Mixture,
    Chosen (withLimit P t) ⟨opsOf op, G⟩ → Named (withLimit P t) n → Action.Supplied (withLimit P t) → LimitData (withLimit P t) ⟨opsOf op, G⟩ (auxOf X t) n (fieldsOf o t)

  rank : ∀ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ →
    SmoothPoints (P := P) ⟨opsOf op, G⟩ → MixedTests P ⟨opsOf op, G⟩
  tests : ∀ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ →
    SmoothPoints (P := P) ⟨opsOf op, G⟩ → ∀ s : Selection P.R, PairAt X s →
    MixedCluster s.S (opsOf op s).star ∧ MixedRunning (G s) (opsOf op s).star

/-- The reconstructed theories and sector data are outputs. -/
theorem construct (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P)
    (choice : Energy.Choice P.tr) (g : Grid D) (l : WordData P op D X n o)
    {u : ℕ → ℕ → ℝ} (lower : VacuumLower (tr := P.tr) u) (sources : XuGap.Filled.CellSources D u)
    (after : Estimates P op X n o) :
    ∃ (t : Selection P.R → Mixture) (E : Euclid (withLimit P t)), ∃ s d G S ξ,
      Conclusion E (auxOf X t) s d G S ξ := by
  have filled : Ordered.FilledCellsO (o.notes D) :=
    ordered_filled g.pos l.contact.zero (XuGap.Filled.cell_bound D u lower sources)
  obtain ⟨G, sw, sm, facts⟩ := functions_of_words choice g l filled
  have p := after.points G sw sm
  have f := facts p
  obtain ⟨t, chosen, named, supplied⟩ := limits_of_words choice g l filled sw p f
  have rk : MixedTests (withLimit P t) ⟨opsOf op, G⟩ := after.rank G sw sm
  have z := inputs_of_facts (P := withLimit P t) choice g (l.withLimit t) filled sw (p.withLimit t)
    ⟨f.points, f.trans, f.rot, f.der, f.refl, f.bound⟩ chosen named supplied
    (.inl rk) (after.limit G sw sm t chosen named supplied)
  exact ⟨t, ⟨opsOf op, G⟩, exact_sector z rk (l.withLimit t).pair (after.tests G sw sm)⟩

#print axioms PhysicalSector.small_closed
#print axioms PhysicalSector.WordData
#print axioms PhysicalSector.PointData
#print axioms PhysicalSector.LimitData
#print axioms PhysicalSector.WordData.withLimit
#print axioms PhysicalSector.PointData.withLimit
#print axioms PhysicalSector.functions_of_words
#print axioms PhysicalSector.limits_of_words
#print axioms PhysicalSector.inputs_of_facts
#print axioms PhysicalSector.Estimates
#print axioms PhysicalSector.construct
end PhysicalSector
