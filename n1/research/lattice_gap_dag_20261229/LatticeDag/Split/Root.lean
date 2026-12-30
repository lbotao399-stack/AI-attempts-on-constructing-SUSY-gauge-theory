import LatticeDag.Split.WardHalf
import LatticeDag.Split.Smooth
import LatticeDag.Split.Ring.Scalar
import LatticeDag.Split.Ring.FreeModel
import LatticeDag.Split.FluxHalf
import LatticeDag.Split.Lattice

/-!
# `Final` from the smaller leaves

`final_of_small`: the three splits (fields, ring, charges) and the leaves about the family of couplings together. The limit theories are not data: they are made in the proof.
The data are `P.tr`, `P.R` (`P.limit` is not used: `SmallLattice.withLimit`), `op`, `D`, `X`, `n`, `o`.
Order: the leaves on words (`SmallLattice`) give the functions `G`; with the leaves on `G` (`SmallPoints`) the reconstruction gives a theory for each selection; `exists_limits` gives the limit
theories `l` with `Chosen`, `Named`, `Supplied`; the leaves that mention the limit theories (`SmallLimit`) are asked for every such `l`. So nothing is circular.
`WardBesideHalf` does not mention the limit theories: it gives the descent of the variation, which their construction needs. `OuterDecayHalf` has the premise of zero energy on them, and it is asked at the end.
Both speak about the currents `J` only. The same for `J̄` is proved when the limit theories are there (`part_of_facts`).
`FluxFormulaHalf` also asks nothing about the mirror (`Split/FluxHalf.lean`). No leaf speaks about the dimensions of the bilinears: `ExpansionBound` and the closed leaf `LinearDilation` give what is
needed (`Split/Charges/Dilation.lean`).
-/

noncomputable section

open GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag

open BoundsSplit FieldNodes Split NameList Construct
open RingSplit.FreeModel (freeM)

variable {P : Programme}

/-- The three estimates for the plain fields, from the ordered ones. No statement about limits is used. -/
theorem bounds_of_ordered {P : Programme} {X : Xi.Auxiliary P} {D : Notes P.tr} {o : Ordered.Fields P} (renorm : OneMap.Renorm X D) (bounds : BoundsLeaves D)
    (contact : Ordered.Contact D o) (filled : Ordered.FilledCellsO (o.notes D)) (reflection : Ordered.ReflectionPositiveO (o.notes D))
    (mass : Ordered.MassComparisonO o.R o.z (o.notes D)) : BoundsSplit.Leaves P.R (tiedScalar P.R D) D := by
  have hC := renorm.conventions
  exact ⟨bounds.grid, hC, gridTranslation_of_raw bounds.translation renorm.shift.translation,
    Ordered.reflectionPositive_of_ordered (D := o.notes D) (fun μ V hV => by obtain ⟨S, h1, h2, h3⟩ := hC.orbit V hV; exact h2 _ (h3 μ V h1)) contact.zero reflection,
    Ordered.filledCells_of_ordered (D := o.notes D) bounds.grid.pos contact.zero filled,
    Ordered.massComparison_of_ordered (D := o.notes D) contact.massive contact.zero mass⟩

/-- The new closed leaves. -/
structure SmallClosed : Prop where
  facts : RingSplit.FreeFacts freeM
  scalar : RingSplit.ScalarStep freeM
  kernel : RingSplit.RegularKernel
  charges : Action.ChargesFromLabels
  total : Action.TotalFromCharge
  dilation : Flow.LinearDilation

/-- The operations of all selections. -/
abbrev opsOf (op : Selection P.R → Moves) (s : Selection P.R) : Ops := (op s).ops

/-- The data on the small torus, for other limit theories. -/
def auxOf (X : Xi.Auxiliary P) (l : Selection P.R → Mixture) : Xi.Auxiliary (withLimit P l) := { X with }

/-- The ordered fields, for other limit theories. -/
def fieldsOf (o : Ordered.Fields P) (l : Selection P.R → Mixture) : Ordered.Fields (withLimit P l) := ⟨o.R, o.z, o.R0, o.z0⟩

/-- The conditions and leaves on words. No limit theory occurs. -/
structure SmallLattice (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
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
  pair : Xi.TwistedPair X
  periodic : PeriodicEstimate X
  shift : TorusTranslation X

/-- The leaves on the functions `E.G`. No limit theory occurs. -/
structure SmallPoints (P : Programme) (E : Euclid P) (n : Names) : Prop where
  labels : Energy.Choice P.tr → Energy.BoxFlux P n → RotationsOnLabels E
  der : Derivatives P E
  chess : Chessboard P E

/-- The leaves on the limit theories `P.limit`. -/
structure SmallLimit (P : Programme) (E : Euclid P) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  outer : Ordered.OuterDecayHalf P o.R n
  -- the small torus
  loc : PeriodicDerivative X E
  null : Xi.NullInP X
  same : Xi.SameExpansion X
  -- charges
  stress : WardLabels.StressWard P
  spin : CurrentSpinHalf P
  square : RSquareHalf P
  half : Action.HalfMultiplet P
  act : Decay.ChargesAct P
  small : Decay.SmallCluster P
  running : Decay.RunningWitness P
  -- the ring relation
  charge : RingSplit.LatticeCharge X E n
  frame : RingSplit.ShortDistanceFrame freeM P
  notClosed : Ring.SquareNotClosed P
  expand : RingSplit.ExpansionBound P
  sectors : SectorFreeLimit P
  -- the fields. It stands here with the premises of `ShortDistanceFrame`, because it follows from that leaf and a count of free polynomials (`LatticeOpen.equations_of_frame`)
  equations : P.VacuumEnergyZero → P.LorentzRestored → FieldEquations P E

/-! ## The leaves without limit theories -/

theorem renorm_withLimit {D : Notes P.tr} {X : Xi.Auxiliary P} (h : OneMap.Renorm X D) (l : Selection P.R → Mixture) :
    OneMap.Renorm (P := withLimit P l) (auxOf X l) D :=
  ⟨h.fields, h.notes, h.atZero, h.generators, h.reflection, h.scalar, h.linear, h.shift, h.plus⟩

/-- `P.limit` is not used in `SmallLattice`. -/
theorem SmallLattice.withLimit {op : Selection P.R → Moves} {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P} (h : SmallLattice P op D X n o)
    (l : Selection P.R → Mixture) : SmallLattice (NameList.withLimit P l) op D (auxOf X l) n (fieldsOf o l) :=
  { renorm := renorm_withLimit h.renorm l, list := h.list, translation := h.translation, contact := ⟨h.contact.massive, h.contact.zero⟩, filled := h.filled, reflection := h.reflection, many := h.many
    mass := h.mass, seam := h.seam, mesh := h.mesh, rotation := h.rotation, kernel := h.kernel, flux := h.flux, ward := h.ward, pair := h.pair, periodic := h.periodic
    shift := h.shift }

/-- `P.limit` is not used in `SmallPoints`. -/
theorem SmallPoints.withLimit {E : Euclid P} {n : Names} (h : SmallPoints P E n) (l : Selection P.R → Mixture) :
    SmallPoints (NameList.withLimit P l) ⟨E.o, E.G⟩ n :=
  { labels := fun c b => ⟨(h.labels c b).full_turn, (h.labels c b).reflected⟩, der := h.der
    chess := fun z D a b c d e f g => h.chess z D a b c d e f g }

/-! ## The functions -/

/-- The functions `G` of the words, and all facts about them. -/
theorem functions {op : Selection P.R → Moves} {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P} (choice : Energy.Choice P.tr)
    (g : Grid D) (l : SmallLattice P op D X n o) :
    ∃ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ ∧ SmoothPoints (P := P) ⟨opsOf op, G⟩ ∧ (SmallPoints P ⟨opsOf op, G⟩ n → LatticeFacts P ⟨opsOf op, G⟩) := by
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
    (c : ClosedLeaves) (g : Grid D) (l : SmallLattice P op D X n o) {G : Selection P.R → Points} (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩) (p : SmallPoints P ⟨opsOf op, G⟩ n) (f : LatticeFacts P ⟨opsOf op, G⟩) :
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
    (small : SmallClosed) (g : Grid D) (l : SmallLattice P op D X n o) {G : Selection P.R → Points} (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (p : SmallPoints P ⟨opsOf op, G⟩ n) (fields : LatticeFacts P ⟨opsOf op, G⟩) (chosen : Chosen P ⟨opsOf op, G⟩) (named : Named P n) (supplied : Action.Supplied P)
    (t : SmallLimit P ⟨opsOf op, G⟩ X n o) : ProgrammePart P ⟨opsOf op, G⟩ D X n o := by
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
  have core : CoreLeaves P n := ⟨l.list.dims, l.list.mirror.toMirrorNames, supplied, t.stress, t.spin, t.square, t.half, t.act, t.small, t.running⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := chargeLeaves_of_core fields cl.closed chosen adj l.renorm words odd plain.ward cl.wardReal named small.charges small.total small.dilation parity t.expand core
  have c : ChargeLeaves P := ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
  have tie := tie_of_leaves fields cl.closed chosen
  have fo := fieldOperators_of_leaves fields cl.closed chosen
  have lo := gradedLocality_of_leaves fields cl.closed chosen
  have lr := lorentzRestored_of_leaves fields cl.closed chosen
  have energy := Energy.vacuumEnergyZero_of_leaves choice named box odd cl.real words fields cl.closed chosen
  have inj : Charges.MixtureInjective P := fun s _ => mixtureInjective_of_leaves fields cl.closed chosen s
  have su := Charges.supercharges_of_leaves fo lr c.scale c.algebra c.spin c.action
  have mi := Charges.mirrorAnomaly_of_leaves fo lo lr su inj c.algebra c.spin c.chiral c.variations c.reflection
  have mu := Charges.currentMultiplet_of_leaves fo lo lr su inj tie c.scale c.chiral c.variations c.reflection mi c.decay c.log
  have an := Charges.anomalyNonzero_of_leaves tie mi c.decay c.log
  have la : Ring.LabelAlgebra P := fun s e =>
    Ring.labelRules (c.scale s e).a_pos.ne' (c.algebra s e).antib (c.algebra s e).mixed (c.algebra s e).δb_der (c.spin s e).spin (c.spin s e).spinb
  have r := RingSplit.ringLeaves t.frame small.facts small.scalar t.notClosed t.charge plain.massZero t.expand small.kernel fields cl.closed chosen words named plain.ward fo lr su mu an la
  exact {
    renorm := l.renorm, contact := l.contact, ordered := ordered, bounds := ⟨g, l.translation⟩, fields := leaves, adjoint := adj
    equations := t.equations energy lr, chosen := chosen, sectors := t.sectors, named := named, name := l.list.name, oddNames := l.list.odd, flux := Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux
    cons := cons, charges := c, ring := r
    xi := ⟨l.pair, periodicBound l.periodic, periodicLimits b l.periodic, periodicLocal l.periodic l.shift t.loc, t.null, t.same⟩ }

/-- The leaves about the functions `G` of the words, and then about every choice of the limit theories. `G` is determined at pairwise different points (`points_unique`).
Without `SmoothPoints`, which is proved, the statement would be false (`not_derivatives`). -/
structure AfterWords (P : Programme) (op : Selection P.R → Moves) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  points : ∀ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ → SmoothPoints (P := P) ⟨opsOf op, G⟩ → SmallPoints P ⟨opsOf op, G⟩ n
  limit : ∀ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ → SmoothPoints (P := P) ⟨opsOf op, G⟩ → ∀ t : Selection P.R → Mixture,
    Chosen (withLimit P t) ⟨opsOf op, G⟩ → Named (withLimit P t) n → Action.Supplied (withLimit P t) → SmallLimit (withLimit P t) ⟨opsOf op, G⟩ (auxOf X t) n (fieldsOf o t)

/-- What `final_of_core` asks for one programme. The functions `G` and the limit theories `t` are made here. -/
theorem programme_of_small (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P)
    (choice : Energy.Choice P.tr) (cl : ClosedPart) (small : SmallClosed) (g : Grid D) (l : SmallLattice P op D X n o) (after : AfterWords P op X n o) :
    ∃ (t : Selection P.R → Mixture) (E : Euclid (withLimit P t)), ProgrammePart (withLimit P t) E D (auxOf X t) n (fieldsOf o t) := by
  obtain ⟨G, sw, sm, facts⟩ := functions choice g l
  have p := after.points G sw sm
  have f := facts p
  obtain ⟨t, chosen, named, supplied⟩ := limits choice cl.closed g l sw p f
  exact ⟨t, ⟨opsOf op, G⟩, part_of_facts (P := withLimit P t) choice cl small g (l.withLimit t) sw (p.withLimit t) ⟨f.points, f.trans, f.rot, f.der, f.refl, f.bound⟩ chosen named supplied
    (after.limit G sw sm t chosen named supplied)⟩

/-- **`Final` from the smallest leaves.** As `final_of_core`, with `SmallLattice` and `AfterWords` in place of `ProgrammePart`; `Chosen`, `Named` and `Supplied` are no conditions any more. -/
theorem final_of_small {fam : CouplingFamily} (S : Energy.Disk fam) {k K : ℕ} {C₁ : ℝ} (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi)
    (h : Energy.CoreLeaves S k K C₁) (f : FamilyClosed) (cl : ClosedPart) (small : SmallClosed) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 hI).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 hI).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, Grid D ∧ SmallLattice P op D X n o ∧ AfterWords P op X n o) : Final := by
  refine final_of_core S h0 hI h f cl cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, g, l, after⟩ := rest δ hδ hQ p c hp hc ch lower
  obtain ⟨t, E, part⟩ := programme_of_small P op D X n o (choice_of_massless e (ch.sub hp' hc')) cl small g l after
  exact ⟨withLimit P t, p', c', hp', hc', e, E, D, auxOf X t, n, fieldsOf o t, part⟩

/-- **`Final` on the lattices of the notes.** The periods are `3^i` and the spacings `1 / (32 · 3^j · 3^(l N))`; the first spacing `a₀` is one of the numbers `1 / (32 · 3^r)`.
`Grid` and the clauses `side`, `size` of `TwoBoxes` are proved here (`Split/Lattice.lean`). The bare coupling stays a choice, with the two estimates `CouplingRate` and `CouplingShift`.
The partition functions on the complex disk are formulas (`Formulas`), so `PartitionSize` needs only the bound and a closed statement (`Split/Partition.lean`). -/
theorem final_of_lattices {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + C₁ < fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (h : Energy.FamilyEstimates S l K C₁)
    (hol : Energy.PartitionHolomorphic) (f : FamilyClosed) (cl : ClosedPart) (small : SmallClosed) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 hI).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 hI).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ SmallLattice P op D X n o ∧ AfterWords P op X n o) : Final := by
  refine final_of_small S h0 hI (h.core lat hK form hol) f cl small cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, l, after⟩ := rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ := ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, ex.grid a, l, after⟩

end LatticeDag

