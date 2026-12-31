import SectorGap.SectorPart
import SectorGap.ZeroLift
import SectorGap.ChargeGrid
import SectorGap.FreeSamples
import SectorGap.PeriodWords
import SectorGap.FitExpansion
import SectorGap.AxisUse
import LatticeDag.Split.Root

/-!
# Reconstruction without a preliminary free-limit hypothesis

The three construction proofs are adapted from LatticeDag.Split.Root
(Claude, Hope7Happiness, at the pinned split revision). Its input
SmallPoints required the free limit even before choosing a theory.
Delay the null test until disintegration. Use the ordered limit at
exactly zero mass to supply a single pair to the anomaly argument.
The frame and the free samples recover the field-equation count.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi Function LatticeDag
open LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct

namespace SectorGap

/-- LatticeDag.SmallLattice with the finite set test for the pair. -/
structure WindowLattice (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- choices
  renorm : OneMap.Renorm X D
  list : ListConditions n
  -- words on the large torus
  translation : GridTranslation D.raw
  contact : Ordered.Contact D o
  filled : Ordered.FilledCellsO (o.notes D)
  reflection : Ordered.ReflectionPositiveO (o.notes D)
  many : Ordered.ManyFieldsO (o.notes D)
  mass : Ordered.MassComparisonO o.R o.z (o.notes D)
  seam : SeamTranslation D.raw
  mesh : LatticeTranslation P.R
  rotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P o.R (opsOf op)
  kernel : Energy.Choice P.tr → Energy.BoxFlux P n → OrderedKernel P
  flux : Energy.FluxFormulaHalf D n
  ward : Ordered.WardBesideHalf P o.R n
  -- the small torus
  pair : Covered X
  periodic : PeriodBaire.Fixed X
  paired : Fit.Paired X
  shift : TorusTranslation X

/-- As in LatticeDag.SmallLattice.withLimit. The finite set test uses
only the geometry, bare parameters and the prescription of X. -/
theorem WindowLattice.withLimit {P : Programme} {op : Selection P.R → Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
    (h : WindowLattice P op D X n o) (l : Selection P.R → Mixture) :
    WindowLattice (NameList.withLimit P l) op D (auxOf X l) n (fieldsOf o l) :=
  { renorm := renorm_withLimit h.renorm l, list := h.list, translation := h.translation
    contact := ⟨h.contact.massive, h.contact.zero⟩, filled := h.filled
    reflection := h.reflection, many := h.many, mass := h.mass, seam := h.seam
    mesh := h.mesh, rotation := h.rotation, kernel := h.kernel, flux := h.flux
    ward := h.ward, pair := h.pair, periodic := h.periodic, shift := h.shift
    paired := by
      intro s
      obtain ⟨t,table,u⟩ := h.paired s
      exact ⟨t,table,fun q e hq he cv => u q e hq he ⟨cv.wordsA,cv.words⟩⟩ }

namespace UV

variable {P : Programme}

/-- The same grid and the same two-point limit, with identical indices. -/
theorem paths {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'}
    {n : Names} (e : Agrees R R') (p : Probe.Paths R n) : Probe.Paths R' n := by
  intro s
  let a := e.symm.equiv s
  exact (Probe.cut_iff s.limit n).mpr ((Probe.cut_iff a.limit n).mp (p a))

/-- Theory inputs after the finite tests for running and both geometries. -/
structure LimitData (P : Programme) (E : Euclid P) (X : Xi.Auxiliary P) (n : Names)
    (o : Ordered.Fields P) : Prop where
  outer : Ordered.OuterDecayHalf P o.R n
  stress : WardLabels.StressWard P
  spin : CurrentSpinHalf P
  square : RSquareHalf P
  half : Action.HalfMultiplet P
  act : Decay.ChargesAct P
  small : Decay.SmallCluster P
  charge : RingSplit.LatticeCharge X E n
  frame : RingSplit.ShortDistanceFrame RingSplit.FreeModel.freeM P
  notClosed : Ring.SquareNotClosed P
  expand : RingSplit.ExpansionBound P
  sectors : SectorFreeLimit P

structure PointFacts (P : Programme) (E : Euclid P) (n : Names) : Prop where
  labels : Energy.Choice P.tr → Energy.BoxFlux P n → RotationsOnLabels E
  der : Derivatives P E
  chess : Chessboard P E

theorem PointFacts.withLimit {E : Euclid P} {n : Names} (h : PointFacts P E n) (l : Selection P.R → Mixture) :
    PointFacts (NameList.withLimit P l) ⟨E.o, E.G⟩ n :=
  { labels := fun c b => ⟨(h.labels c b).full_turn, (h.labels c b).reflected⟩, der := h.der
    chess := fun z D a b c d e f g => h.chess z D a b c d e f g }

/-! ## The functions -/

/-- The functions `G` of the words, and all facts about them. -/
theorem functions {op : Selection P.R → Moves} {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P} (choice : Energy.Choice P.tr)
    (g : Grid D) (l : WindowLattice P op D X n o) :
    ∃ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ ∧ SmoothPoints (P := P) ⟨opsOf op, G⟩ ∧ (PointFacts P ⟨opsOf op, G⟩ n → LatticeFacts P ⟨opsOf op, G⟩) := by
  have b := bounds_of_ordered l.renorm ⟨g, l.translation⟩ l.contact l.filled l.reflection l.mass
  have box := Energy.boxFlux_of_formula b (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
  have near := near_of_ordered l.renorm l.contact l.many l.mass
  obtain ⟨G, sw, sm, co⟩ := words_of_rotation (opsOf op) l.renorm.fields (wordRotation_of_ordered near (l.rotation choice box)) (l.kernel choice box)
  refine ⟨G, separatedWordsO near sw, sm, fun p => ?_⟩
  have hC := l.renorm.conventions
  have many : ManyFields D := Ordered.manyFields_of_ordered (D := o.notes D) (fun i N V => (hC.linear i N V).map_zero) l.contact.zero l.many
  have hs : SeamTranslation D := seamTranslation_of_raw g l.seam l.renorm.shift.translation
  have hθ : ∀ V, D.θ 0 (Symmetry.lpar V) = Symmetry.lpar (D.θ 0 V) := fun V => by
    rw [l.renorm.reflection, l.renorm.reflection, Symmetry.lrefl_lpar]
  have adj := adjoint_ops op G (l.renorm.reflection 0)
  have q := p.labels choice box
  have pt := pointFunctions sw sm l.renorm.fields q.full_turn
  have tr := translations b l.mesh pt
  have rot := rotations_of_labels b l.mesh hθ pt adj co q
  have refl := reflectionPositivity b hs l.mesh adj pt rot
  exact LatticeLeaves.facts ⟨pt, tr, rot, p.der, refl, l.seam, many, p.chess⟩ b l.renorm.shift.translation adj

/-- **The limit theories**, from leaves that do not mention them. -/
theorem limits {op : Selection P.R → Moves} {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P} (choice : Energy.Choice P.tr)
    (c : ClosedLeaves) (g : Grid D) (l : WindowLattice P op D X n o) {G : Selection P.R → Points} (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩) (p : PointFacts P ⟨opsOf op, G⟩ n) (f : LatticeFacts P ⟨opsOf op, G⟩) :
    ∃ t : Selection P.R → Mixture, Chosen (withLimit P t) ⟨opsOf op, G⟩ ∧ Named (withLimit P t) n ∧ Action.Supplied (withLimit P t) :=
  have built : ∀ s : Selection P.R, ∃ M, Built s.S (G s) (opsOf op s) M := fun s =>
    built_of_leaves c.space c.poincare c.fields c.covariant c.tube c.swap ⟨f.points s, f.trans s, f.rot s, f.der s, f.refl s, f.bound s⟩
  exists_limits (E := ⟨opsOf op, G⟩) built (fun _ => rfl)
    (p.labels choice (Energy.boxFlux_of_formula (bounds_of_ordered l.renorm ⟨g, l.translation⟩ l.contact l.filled l.reflection l.mass)
      (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux))).full_turn
    l.list.mirror (Ordered.descends_of_half sw f built l.ward)

/-! ## One programme -/

/-- What `final_of_core` asks for one programme, for functions `G` and limit theories that are given. -/
theorem part_of_facts {op : Selection P.R → Moves} {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P} (choice : Energy.Choice P.tr) (cl : ClosedPart)
    (small : SmallClosed) (g : Grid D) (l : WindowLattice P op D X n o) {G : Selection P.R → Points} (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (p : PointFacts P ⟨opsOf op, G⟩ n) (fields : LatticeFacts P ⟨opsOf op, G⟩) (chosen : Chosen P ⟨opsOf op, G⟩) (named : Named P n) (supplied : Action.Supplied P)
    (probe : AxisTest.Signal (zeroRen X) n ∨ Probe.Paths (zeroRen X) n) (samples : FreeSamples.Samples)
    (t : LimitData P ⟨opsOf op, G⟩ X n o) :
    SectorPart P ⟨opsOf op, G⟩ D X n o ∧
      (AxisTest.Signal (zeroRen X) n → ∀ s, Nonempty (Point.Steps (Profiles.evaluate (G s)))) := by
  have b := bounds_of_ordered l.renorm ⟨g, l.translation⟩ l.contact l.filled l.reflection l.mass
  have adj := adjoint_ops op G (l.renorm.reflection 0)
  have leaves : FieldLeaves P ⟨opsOf op, G⟩ D n := ⟨fun _ _ => fields.points, fields.trans, fun _ _ => fields.rot, p.der, fields.refl, l.seam, p.chess⟩
  have box := Energy.boxFlux_of_formula b (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
  -- the halves for `J̄`
  have pa := (p.labels choice box).full_turn
  have ward := Ordered.wardBeside_of_half sw fields (built fields cl.closed chosen) (fun _ => rfl) pa l.list.mirror l.list.odd l.ward
  have outer := Ordered.outerDecay_of_half sw fields (built fields cl.closed chosen) (fun _ => rfl) pa l.list.mirror l.list.odd t.outer
  have ordered : Ordered.Leaves X D ⟨opsOf op, G⟩ n o := ⟨l.filled, l.reflection, l.many, l.mass, fun _ _ => sw, Ordered.euclideanWardO_of_ward named ward outer⟩
  have plain := Ordered.plain_of_ordered l.renorm g.pos l.contact ordered
  have words := plain.words choice box
  have parity := OneMap.parityOfLabels_of_covariant fields cl.closed chosen words l.renorm.fields
  have cons := Ordered.conservedBeside_of_ward (near_of_ordered l.renorm l.contact l.many l.mass) ward
  have odd := Energy.oddCurrents_of_conserved cons l.list.odd named parity words fields cl.closed chosen
  have energy := Energy.vacuumEnergyZero_of_leaves choice named box odd cl.real words fields cl.closed chosen
  have limP := PeriodBaire.limitsP b l.periodic
  obtain ⟨np,dv,same⟩ := (Fit.paired_iff fields cl.closed chosen words plain.massZero
    t.frame energy limP parity).mp l.paired
  have eqs := FreeSamples.equations fields cl.closed chosen energy t.frame samples
  have mass := agree_of_plain l.renorm plain
  have test : Charges.ChiralLabels P → Probe.Paths P.R n := by
    rcases probe with axis | one
    · exact axis.probe mass fields cl.closed chosen named energy
    · exact fun _ => paths mass.symm one
  have core : ChargeGrid P n := ⟨l.list.dims, l.list.mirror.toMirrorNames, supplied,
    t.stress, t.spin, t.square, t.half, t.act, t.small, test⟩
  have c := charge_facts fields cl.closed chosen adj l.renorm words odd plain.ward cl.wardReal named
    small.charges small.total small.dilation parity t.expand core
  have tie := tie_of_leaves fields cl.closed chosen
  have fo := fieldOperators_of_leaves fields cl.closed chosen
  have lo := gradedLocality_of_leaves fields cl.closed chosen
  have lr := lorentzRestored_of_leaves fields cl.closed chosen
  have inj : Charges.MixtureInjective P := fun s _ => mixtureInjective_of_leaves fields cl.closed chosen s
  have su := Charges.supercharges_of_leaves fo lr c.scale c.algebra c.spin c.action
  have mi := Charges.mirrorAnomaly_of_leaves fo lo lr su inj c.algebra c.spin c.chiral c.variations c.reflection
  have nonzero := c.terms tie mi
  have mu := multiplet fo lo lr su inj c.scale c.chiral c.variations c.reflection nonzero
  have an := anomaly nonzero
  have la : Ring.LabelAlgebra P := fun s e =>
    Ring.labelRules (c.scale s e).a_pos.ne' (c.algebra s e).antib (c.algebra s e).mixed (c.algebra s e).δb_der (c.spin s e).spin (c.spin s e).spinb
  have r := RingSplit.ringLeaves t.frame small.facts small.scalar t.notClosed t.charge plain.massZero t.expand small.kernel fields cl.closed chosen words named plain.ward fo lr su mu an la
  have mir (s : Selection P.R) := mirrorT_of_names adj (l.renorm.reflection 0) l.list.mirror.toMirrorNames
    (named s) (built fields cl.closed chosen s)
  have charge (s : Selection P.R) : ∃ ch, Ring.ChargeSymmetry (P.limit s).T ch ∧
      ∀ μ α, ch ((P.limit s).T.Jb μ α) = Complex.I • (P.limit s).T.Jb μ α := by
    obtain ⟨q,C⟩ := t.charge
    obtain ⟨ch,h,hc⟩ := RingSplit.exists_charge fields cl.closed chosen words named
      plain.ward plain.massZero C s (energy s)
    refine ⟨ch,h,fun μ α => ?_⟩
    rw [← (named s).Jb, ← hc, C.Jb]
  refine ⟨?_,fun signal => signal.running mass fields cl.closed chosen named energy c l.list.dims mir charge⟩
  exact {
    renorm := l.renorm, contact := l.contact, ordered := ordered, bounds := ⟨g, l.translation⟩, fields := leaves, adjoint := adj
    equations := eqs, chosen := chosen, sectors := t.sectors, named := named, name := l.list.name, oddNames := l.list.odd, flux := Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux
    cons := cons, charges := c, ring := r
    xi := ⟨l.pair, PeriodBaire.bound l.periodic, limP,
      PeriodBaire.locality l.periodic l.shift dv, np, same⟩ }

end UV
end SectorGap
#print axioms SectorGap.WindowLattice.withLimit
#print axioms SectorGap.UV.paths
#print axioms SectorGap.UV.functions
#print axioms SectorGap.UV.limits
#print axioms SectorGap.UV.part_of_facts
