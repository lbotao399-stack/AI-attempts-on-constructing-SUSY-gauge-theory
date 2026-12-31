import SectorGap.SectorPart
import SectorGap.ZeroMass
import SectorGap.Root
import SectorGap.Plus
import SectorGap.PeriodicRules

/-!
# Keep the actual trajectory of the leaf construction

The assembly through the Xi and ring nodes follows LatticeDag.final_of_leaves
and LatticeDag.final_of_family (PRs 1862 and 1952). The strong conclusion retains
the selection, the normalized plus label and the ground-state obstruction
before splitting. The rank bound uses one sector instead of a separate Euclidean limit.
-/

open LatticeGap LatticeDag

namespace SectorGap

/-- A sector condition that may use the same field and continuation inputs. -/
def Extra (P : Programme) (p : GoT.Theory → Prop) : Prop :=
  SectorContinuation → P.Tie → P.FieldOperators → P.GradedLocality → P.LorentzRestored →
  P.Supercharges → P.StressTranslates → P.AlmostEverySector p

theorem extra_true (P : Programme) : Extra P (fun _ => True) :=
  fun _ _ _ _ _ _ _ _ _ _ _ => Filter.Eventually.of_forall fun _ => trivial

theorem extra_nonfree (P : Programme) (running : P.RunningSectors) (words : SeparatedWords P) :
    Extra P Nonfree :=
  fun c4 tie fo lo lr su st =>
    Programme.nonfreeSectors P running (cumulantSectors P c4 tie fo lo lr su st words)

/-- One actual member of a full set, with all the common energy
estimates and the physically named signal in that member. -/
def OneNamed {P : Programme} (X : LatticeGap.Xi.Auxiliary P) (s : Selection P.R)
    (p : GoT.Theory → Prop) : Prop :=
  ∃ (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ), RingAt (P.limit s).T S ξ ∧ ξ ≠ 0 ∧
    (ExtraGround (P.limit s).T ∧ ¬ GoT.MassGap (P.limit s).T) ∧
    ∃ (b : ℂ) (V : Label) (δ : ℝ), FixedPlus X b V δ ∧ PairRead X s (b^2 * ξ) ∧
    ∃ D : Decomposition (P.limit s).T, Decomposes D ∧ ∃ G,
      let v := family (P.limit s) D G
      IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) v ∧
      ∃ (σ : Label → Label) (A : Set v.Λ), MeasurableSet A ∧ (∀ᵐ a ∂v.μ, a ∈ A) ∧
        (∀ W, OnSet v A W) ∧ ∃ a ∈ A, InSector v σ a ∧ GoT.SYM (v.T a) ∧ p (v.T a) ∧
          v.read a V = b • (v.T a).φ ∧
          ∃ u : ℂ, Signal (v.T a) (v.read a V) u ∧ u ^ 2 = b ^ 2 * ξ ∧ u ≠ 0

theorem NamedLimit.one {P : Programme} {s : Selection P.R} {X : LatticeGap.Xi.Auxiliary P}
    {p q : GoT.Theory → Prop} {b : ℂ} {V : Label} {δ : ℝ}
    (h : NamedLimit X s p b V δ) (e : EnergyZero (P.limit s).T)
    (occurs : Occurs P q) : OneNamed X s q := by
  obtain ⟨S,ξ,r,ne,ground,k,_,pair,D,hd,G,lim,_,eq,z,σ,A,m,full,onA,sec,_⟩ := h
  obtain ⟨a,ha,pr⟩ := occurs s e D hd (fun a => a ∈ A) full
  obtain ⟨w,sym,_,_,sq,sig⟩ := sec a ha
  refine ⟨S,ξ,r,ne,ground,b,V,δ,k,pair,D,hd,G,lim,σ,A,m,full,onA,a,ha,
    w,sym,pr,eq a,b * z a,sig,by rw [mul_pow,sq],mul_ne_zero k.nz ?_⟩
  intro ez
  exact ne (by rw [← sq,ez]; simp)

/-- One named choice works for every selection and for both signs. -/
structure AllSelections {P : Programme} (X : LatticeGap.Xi.Auxiliary P) (p : GoT.Theory → Prop) : Prop where
  has : Nonempty (Selection P.R)
  same : ∃ b V δ, FixedPlus X b V δ ∧ ∀ s, NamedLimit X s p b V δ
  fields : P.FieldOperators
  energy : P.VacuumEnergyZero
  running : RunningTests P → P.RunningSectors
  fewer : P.RunningSectors → FourTests P → Occurs P Nonfree

theorem programme_mass {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}
    (l : SectorPart P E D X n o) : LatticeDag.Xi.MassZero X :=
  (Ordered.plain_of_ordered l.renorm l.bounds.grid.pos l.contact l.ordered).massZero

/-- Common conclusions before adding the two optional tests on smeared words.
In particular the pointwise application needs neither test. -/
structure CommonSelections {P : Programme} (X : LatticeGap.Xi.Auxiliary P)
    (p : GoT.Theory → Prop) : Prop where
  has : Nonempty (Selection P.R)
  same : ∃ b V δ, FixedPlus X b V δ ∧ ∀ s, NamedLimit X s p b V δ
  fields : P.FieldOperators
  energy : P.VacuumEnergyZero
  continuation : SectorContinuation
  tie : P.Tie
  locality : P.GradedLocality
  lorentz : P.LorentzRestored
  charges : P.Supercharges
  stress : P.StressTranslates

set_option maxHeartbeats 1000000 in
theorem common_selections {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}
    (cl : ClosedPart) (choice : Energy.Choice P.tr) (l : SectorPart P E D X n o)
    {p q : GoT.Theory → Prop} (prove : Supply p q) (extra : Extra P p) : CommonSelections X q := by
  obtain ⟨closed,v,constant,ward,torus,shell,real,wardReal,average⟩ := cl
  obtain ⟨renorm,contact,ordered,bounds,leaves,adjoint,equations,chosen,sectors,named,
    name,oddNames,flux,cons,c,r,x⟩ := l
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
  have nonzero := c.terms tie mi
  have mu := UV.multiplet fo lo lr su inj c.scale c.chiral c.variations c.reflection nonzero
  have an := UV.anomaly nonzero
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
  obtain ⟨z,V,δ,plus⟩ := calibrate named name renorm.plus plain.massZero tie
    (Xi.clauses_of_nodes fo lo lr su mu an st cu ro) x.pair
    (periodic_of_positive fields closed chosen words plain.massZero
      (OneMap.latticeParity_of_covariant X renorm.periodic parity) x.bound x.limits x.loc x.null x.same)
    (Xi.auxiliaryTransfer_of_leaves constant ward torus shell) sy Xi.Pair.twoPointIsXi
  have has := BoundsSplit.selection_of_leaves b
  have c4 := Sectors.sectorContinuation_of_leaves v.smearing v.dense v.tube
  have c2 := Sectors.disintegration_of_leaves v.lorentz v.central v.fibres v.charges v.vacuum
  have h := signed_of_selection P prove c2
    (Sectors.sectorExpansion_of_leaves v.localization v.products v.point v.form)
    c4 has tie
    (UV.null_of_sectors c2 fo energy lo lr su st sectors) fo energy lo lr su mu an st cu ro
    (Ring.expansion_of_leaves _ r.euclidean products)
    (Ring.ring_of_leaves _ fo lr su la mu cu inj constantPair r.exact
      (NeutralExp.neutralExpansion_of_leaves r.euclidean tie fo lr mu inj products constantPair) average) plus.nonzero
    (FieldNodes.fieldsInSectors_of_leaves fields closed chosen equations sectors)
    (extra c4 tie fo lo lr su st)
  exact ⟨has, ⟨z,V,δ,plus,fun s => (h.2 s).named plus (energy s)⟩, fo, energy,
    c4,tie,lo,lr,su,st⟩

theorem named_via {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}
    (cl : ClosedPart) (choice : Energy.Choice P.tr) (l : SectorPart P E D X n o)
    {p q : GoT.Theory → Prop} (prove : Supply p q) (extra : Extra P p) : AllSelections X q := by
  obtain ⟨has,same,fo,energy,c4,tie,lo,lr,su,st⟩ := common_selections cl choice l prove extra
  exact ⟨has,same,fo,energy,runningSectors P c4 tie fo lo lr su st,
    one_nonfree P c4 tie fo lo lr su st⟩

theorem named_of_leaves {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}
    (cl : ClosedPart) (choice : Energy.Choice P.tr) (l : SectorPart P E D X n o)
    (p : GoT.Theory → Prop) (extra : Extra P p) : AllSelections X p :=
  named_via cl choice l (usual p) extra

/-- One nonfree sector requires only two- and four-point rows at zero
mass in the fourth-cumulant argument. The interior estimate is part of MasslessRunning. -/
theorem one_of_leaves {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}
    (cl : ClosedPart) (choice : Energy.Choice P.tr) (l : SectorPart P E D X n o)
    (running : MasslessRunning X) (words : MasslessTests X (fun i => i ≠ 0)) :
    ∃ s, OneNamed X s Nonfree := by
  have h := named_of_leaves cl choice l _ (extra_true P)
  obtain ⟨s⟩ := h.has
  obtain ⟨_,_,_,_,every⟩ := h.same
  exact ⟨s, (every s).one (h.energy s)
    (h.fewer (h.running ((masslessRunning_iff (programme_mass l)).mp running))
      ((masslessTests_iff (programme_mass l) _).mp words))⟩

/-- All seven controls include a word of length eight. -/
theorem nonfree_of_leaves {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}
    (cl : ClosedPart) (choice : Energy.Choice P.tr) (l : SectorPart P E D X n o)
    (running : MasslessRunning X) (words : MasslessTests X (fun _ => True)) :
    AllSelections X Nonfree := by
  refine named_of_leaves cl choice l Nonfree ?_
  intro c4 tie fo lo lr su st
  exact extra_nonfree P
    (runningSectors P c4 tie fo lo lr su st ((masslessRunning_iff (programme_mass l)).mp running))
    ((masslessTests_iff (programme_mass l) _).mp words) c4 tie fo lo lr su st

/-- Almost every sector from rows of length at most four. The collision
test uses an axial insertion and a three-point comparison. -/
theorem collision_of_leaves {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}
    (cl : ClosedPart) (choice : Energy.Choice P.tr) (l : SectorPart P E D X n o)
    (running : MasslessRunning X) (words : MasslessCollision X) :
    AllSelections X Nonfree := by
  refine named_of_leaves cl choice l Nonfree ?_
  intro c4 tie fo lo lr su st
  exact Programme.nonfreeSectors P
    (runningSectors P c4 tie fo lo lr su st ((masslessRunning_iff (programme_mass l)).mp running))
    (collisionSectors P c4 tie fo lo lr su st ((masslessCollision_iff (programme_mass l)).mp words))

theorem AllSelections.finalNonfree {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
    (h : AllSelections X Nonfree) : FinalNonfree := by
  obtain ⟨s⟩ := h.has
  obtain ⟨_,_,_,_,every⟩ := h.same
  exact (every s).signed.nonfree

/-- Retain the one coupling and both refinements in the conclusion. The
coupling conditions may be any countable family of almost-everywhere
properties. The construction of the programme still has to be supplied. -/
theorem named_of_family {fam : CouplingFamily} {B : Energy.Boxes fam}
    (h : Energy.FamilyLeaves B) (cl : ClosedPart) {S : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict fam.I, S n δ)
    (p : GoT.Theory → Prop)
    (rest : ∀ δ ∈ fam.I, (∀ n, S n δ) → ∀ (q : ℕ → ℕ) (hq : StrictMono q),
      Energy.Choice ((fam.tr δ).sub q B.c hq B.mono) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub q B.c hq B.mono) (fun i N => B.w δ (q i) (B.c N)) →
      ∃ (P : Programme) (q' c' : ℕ → ℕ) (hq' : StrictMono q') (hc' : StrictMono c'),
        P.tr = ((fam.tr δ).sub q B.c hq B.mono).sub q' c' hq' hc' ∧
        (∃ E D X n o, SectorPart P E D X n o) ∧ Extra P p) :
    ∃ δ ∈ fam.I, (∀ n, S n δ) ∧ ∃ (q : ℕ → ℕ) (hq : StrictMono q),
      ∃ (P : Programme) (q' c' : ℕ → ℕ) (hq' : StrictMono q') (hc' : StrictMono c'),
        P.tr = ((fam.tr δ).sub q B.c hq B.mono).sub q' c' hq' hc' ∧
        Energy.Choice P.tr ∧ ∃ E D X n o, SectorPart P E D X n o ∧ AllSelections X p := by
  obtain ⟨δ, hδ, hS, q, hq, ch, lower⟩ := Energy.choice_of_leaves h cond
  obtain ⟨P, q', c', hq', hc', e, ⟨E, D, X, n, o, l⟩, extra⟩ := rest δ hδ hS q hq ch lower
  have choice : Energy.Choice P.tr := e ▸ ch.sub hq' hc'
  exact ⟨δ, hδ, hS, q, hq, P, q', c', hq', hc', e, choice, E, D, X, n, o, l,
    named_of_leaves cl choice l p extra⟩

end SectorGap

#print axioms SectorGap.programme_mass
#print axioms SectorGap.common_selections
#print axioms SectorGap.named_via
#print axioms SectorGap.extra_nonfree
#print axioms SectorGap.named_of_leaves
#print axioms SectorGap.named_of_family
#print axioms SectorGap.one_of_leaves
#print axioms SectorGap.nonfree_of_leaves
#print axioms SectorGap.AllSelections.finalNonfree
#print axioms SectorGap.collision_of_leaves
