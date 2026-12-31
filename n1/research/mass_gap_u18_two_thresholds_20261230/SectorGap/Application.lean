import SectorGap.Contract
import SectorGap.Suppliers
import SectorGap.FreeClosed
import SectorGap.FluxEnergy
import SectorGap.InverseLocal
import SectorGap.MomentWords
import SectorGap.DiskFamily
import SectorGap.PhysicalCharges
import SectorGap.ChargedFamily
import SectorGap.CutoffFamily
import SectorGap.ProjectedReadings
import SectorGap.CorrectedWords
import SectorGap.BlockProgramme
import SectorGap.JetMagnetic
import SectorGap.MixedProgramme
import SectorGap.DipoleProgramme
import SectorGap.ReverseProgramme
import SectorGap.StressEquivalent
import SectorGap.PlainFamily
import SectorGap.WindowFamily

/-!
# The selected interacting sector and its registered continuum threshold

The general leaf assembly is instantiated here with the direct H1
application. The other specialization via GoT is not used in this proof.
The remaining lattice and moment inputs are hypotheses.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Filter Set GoT LatticeGap LatticeDag

namespace SectorGap

def Output (T : Theory) := Nonfree T ∧
  ∃ (h : SYM T) (A : Continuum T) (e : ℝ), NativeWitness h A e ∧
    (Ready T → Nonempty (Inputs h A))

theorem direct : Supply LogRunning Output := by
  intro T h running
  obtain ⟨A,ready⟩ := choose_ready h
  obtain ⟨e,w⟩ := A.native h
  have nf : Nonfree T := ⟨not_gauss h w.physical,running.not_majoranaPair,running.not_canonical⟩
  exact ⟨⟨e,w.physical.positive,w.physical.spectrum,w.physical.form⟩,nf,h,A,e,w,ready⟩

theorem here {T : Theory} {V : T.L} {b z ξ : ℂ} (a : Output T)
    (v : Value T z) (sq : z ^ 2 = ξ) (eq : V = b • T.φ)
    (pos : 0 < (b^2 * ξ).re) {u : ℝ} (real : b * z = (u:ℂ) ∨ b * z = -(u:ℂ))
    (r : ((b^2 * ξ).re : ℂ) = b^2 * ξ) (priced : RegisteredScalar (b^2 * ξ).re) :
    CheckedSector T V b z ξ := by
  obtain ⟨nf,h,A,_,w₀,ready⟩ := a
  obtain ⟨c,nz,id,read⟩ := w₀.pin
  have scale : T.star V = (conj b * c) • T.φb := by rw [eq,map_smulₛₗ,id,smul_smul]
  have pin := real_pin (read z v) u real
  obtain ⟨source,e,w⟩ := A.on_reading h scale pin (by rw [mul_pow,sq]) pos
  have cuts : ∀ r, PhysicalGap T r → ScalarCut T V b z r := by
    intro r gap K t ht f
    rw [gap.read K ht,eq,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
      Submodule.coe_smul,inner_smul_right,v f,mul_assoc]
  refine ⟨nf,v,sq,eq,h,A,e,c,w,w.terminal,Charges.four A h w.physical,extreme h,excitation h w.physical,?_,nz,id,read z v,?_,
    pin,point_signal h A eq v,cuts e w.physical,source,
    at_registry A source (point_signal h A eq v) w r priced⟩
  · intro m
    obtain ⟨r,k,same⟩ := compare_registered w ready m
    exact ⟨r,k,Charges.four A h k.physical,excitation h k.physical,cuts r k.physical,same⟩
  rw [read z v,← map_pow,sq]

theorem CheckedSector.lower {T : Theory} {V : T.L} {b z ξ : ℂ}
    (h : CheckedSector T V b z ξ) :
    ∃ e > 0, ∀ d, 0 < d → d ≤ e → AtThreshold T V b z d := by
  obtain ⟨_,v,_,eq,k,A,e,_,a,_⟩ := h
  refine ⟨e,a.physical.positive,fun d hd de => ?_⟩
  have w := a.down hd de
  refine ⟨k,A,w,w.terminal,Charges.four A k w.physical,excitation k w.physical,?_⟩
  intro K t ht f
  rw [w.physical.read K ht,eq,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
    Submodule.coe_smul,inner_smul_right,v f,mul_assoc]

/-- On the specific model returned by the tagged application, the
second call needs the remaining readings only here. For each field
one can choose a growth test or a polynomial inverse test. -/
theorem CheckedSector.registered_on {T : Theory} {V : T.L} {b z ξ : ℂ}
    (s : CheckedSector T V b z ξ) :
    ∃ (h : SYM T) (A : Continuum T) (e : ℝ),
      NativeWitness h A e ∧ AtRegistry h A V (b*z) (b^2 * ξ) e ∧ Charges.Closed A ∧ Charges.Reconstructed T ∧
      (WordRange.ScalarTests T → Readings h A →
        ∃ r, Witness h A r ∧ Charges.Four A r ∧ OddExcitation T r ∧
          ScalarCut T V b z r ∧ ∀ v, A.M.J.cut e v = A.M.J.cut r v) := by
  obtain ⟨_,val,_,eq,h,A,e,_,w,_,_,_,_,_,_,_,_,_,_,_,_,_,reg⟩ := s
  refine ⟨h,A,e,w,reg,Charges.closed A,Charges.physical A h,fun tests data => ?_⟩
  obtain ⟨r,u⟩ := registered h A ⟨data,WordRange.graph_of_tests h A.M tests⟩
  refine ⟨r,u,Charges.four A h u.physical,excitation h u.physical,?_,
    fun v => (w.cut v).trans (u.cut v).symm⟩
  intro K t ht f
  rw [u.physical.read K ht,eq,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
    Submodule.coe_smul,inner_smul_right,val f,mul_assoc]

/-- Test only the component outside the charge image. The lift is
constructed before applying the registered continuum theorem. -/
theorem CheckedSector.registered_projected {T : Theory} {V : T.L} {b z ξ : ℂ}
    (s : CheckedSector T V b z ξ) :
    ∃ (h : SYM T) (A : Continuum T) (e : ℝ),
      NativeWitness h A e ∧ AtRegistry h A V (b*z) (b^2 * ξ) e ∧ Charges.Closed A ∧ Charges.Reconstructed T ∧
      (WordRange.ScalarTests T → ProjectedReadings h A →
        ∃ r, Witness h A r ∧ Charges.Four A r ∧ OddExcitation T r ∧
          ScalarCut T V b z r ∧ ∀ v, A.M.J.cut e v = A.M.J.cut r v) := by
  obtain ⟨h,A,e,n,r,x,y,u⟩ := s.registered_on
  refine ⟨h,A,e,n,r,x,y,fun tests w => ?_⟩
  obtain ⟨data⟩ := ProjectedReadings.supply h A w
  exact u tests data

theorem pair_threshold {v : Vacua} {A : Set v.Λ} {V : Label} {z : v.Λ → ℂ}
    {b ξ : ℂ} {δ : ℝ}
    (law : Oriented v.μ A (fun a => b * z a) δ)
    (ok : ∀ a ∈ A, CheckedSector (v.T a) (v.read a V) b (z a) ξ) :
    OppositePair v A V b z := by
  obtain ⟨a,ha,t,ht,p,n,eq,_⟩ := law
  obtain ⟨e,he,be⟩ := (ok a ha).lower
  obtain ⟨f,hf,bf⟩ := (ok t ht).lower
  have good := lt_min he hf
  exact ⟨a,ha,t,ht,p,n,eq,min e f,good,be _ good (min_le_left _ _),bf _ good (min_le_right _ _)⟩

theorem NamedLimit.apply {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
    {s : Selection P.R} {b : ℂ} {V : Label} {δ : ℝ}
    (mass : Agrees P.R (zeroRen X)) (fo : P.FieldOperators) (en : EnergyZero (P.limit s).T)
    (h : NamedLimit X s Output b V δ) : Application X s b V δ := by
  obtain ⟨S,ξ,r,nz,ground,k,low,pair,D,hd,G,lim,_,eq,z,σ,A,m,full,onA,sec,both⟩ := h
  obtain ⟨real,response⟩ := k.response s en r
  have profile := profile_test response
  have sq (a) (ha : a ∈ A) : (b * z a)^2 = ((b^2 * ξ).re : ℂ) := by
    rw [mul_pow,(sec a ha).2.2.2.2.1,real]
  have law := real_values both sq k.pos low
  have ok (a) (ha : a ∈ A) :
      CheckedSector ((family (P.limit s) D G).T a) ((family (P.limit s) D G).read a V) b (z a) ξ := by
    obtain ⟨_,_,out,val,sz,_⟩ := sec a ha
    exact here out val sz (eq a) (k.pos.trans_le low) (law.2.2.1 a ha) real profile.paid
  refine ⟨S,ξ,r,nz,ground,low,pair,D,hd,G,lim,(mass.sub s.hp s.hc).transport lim,
    z,σ,A,m,full,onA,fun a ha => ⟨(sec a ha).1,ok a ha⟩,both,
    broad (fo s).1 (fo s).2 hd m full
      (fun a ha => ⟨(sec a ha).1.good.wightman.spectrum,(sec a ha).1.physical⟩) both,real,response,profile,calibrate_full k en response,law,
    different_sectors (σ := σ) (V := V) (fun a ha =>
      ⟨(sec a ha).1,(sec a ha).2.1,(sec a ha).2.2.2.1,eq a⟩),
    pair_threshold both ok⟩

theorem Application.nonfree {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
    {s : Selection P.R} {b : ℂ} {V : Label} {δ : ℝ}
    (h : Application X s b V δ) : FinalNonfree := by
  obtain ⟨_,_,_,_,_,_,_,D,_,G,lim,_,_,_,_,_,full,_,sec,_⟩ := h
  exact ⟨_,_,family _ D G,lim,full.mono fun a ha => ⟨(sec a ha).1.good,(sec a ha).2.1⟩⟩

/-- E4 is supplied on every SYM sector obtained by the disintegration.
The only additional tests here are for the interacting field. -/
theorem registered_of_leaves {P : Programme} {E : FieldNodes.Euclid P}
    {D : BoundsSplit.Notes P.tr} {X : LatticeGap.Xi.Auxiliary P} {n : FieldNodes.Names}
    {o : Ordered.Fields P} (choice : Energy.Choice P.tr) (l : SectorPart P E D X n o)
    (rest : Extra P LogRunning) : Conclusion X := by
  have a := common_selections Suppliers.discharge choice l direct rest
  obtain ⟨b,V,δ,cal,every⟩ := a.same
  obtain ⟨s⟩ := a.has
  have mass := fixed_period l
  exact ⟨⟨s⟩,mass,⟨b,V,δ,cal,fun t => (every t).apply mass a.fields (a.energy t)⟩,
    ((every s).apply mass a.fields (a.energy s)).nonfree, mass_interval mass⟩

/-- Alternative, on smeared words at mass zero and with the separate
interior estimate. The pointwise proof below does not require it. -/
theorem of_smeared {P : Programme} {E : FieldNodes.Euclid P}
    {D : BoundsSplit.Notes P.tr} {X : LatticeGap.Xi.Auxiliary P} {n : FieldNodes.Names}
    {o : Ordered.Fields P} (choice : Energy.Choice P.tr) (l : SectorPart P E D X n o)
    (running : MasslessRunning X) : Conclusion X := by
  refine registered_of_leaves choice l ?_
  intro c4 tie fo lo lr su st s e de hd
  exact runningSectors P c4 tie fo lo lr su st
    ((masslessRunning_iff (programme_mass l)).mp running) s e de hd

theorem registered_of_data {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
    (choice : Energy.Choice P.tr) (h : Data X) : Conclusion X := by
  obtain ⟨E,D,n,o,l,observed⟩ := h
  refine registered_of_leaves choice l ?_
  rcases observed with ⟨tests,_,expand⟩ | ⟨tests,_⟩
  · exact Point.extra_two choice l Suppliers.fields Suppliers.vacua expand tests
  · exact Point.extra choice l Suppliers.fields tests

theorem Application.zero {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
    {s : Selection P.R} {b : ℂ} {V : Label} {δ : ℝ}
    (h : Application X s b V δ) :
    At ((BoundsSplit.massless P.tr).sub s.p s.c s.hp s.hc) := by
  obtain ⟨_,_,_,_,_,_,_,D,_,G,_,lim,_,_,_,_,full,_,sec,_⟩ := h
  exact ⟨(zeroRen X).sub s.p s.c s.hp s.hc,family _ D G,lim,
    full.mono fun a ha => ⟨(sec a ha).1.good,(sec a ha).2.1⟩⟩

/-- A single decomposition and conull set serve the signed, calibrated
pair, the native registry and the original closed charge products.
Both lattice identifications refer to this very family of theories. -/
theorem Application.charged {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
    {s : Selection P.R} {b : ℂ} {V : Label} {δ : ℝ}
    (h : Application X s b V δ) :
    ∃ (v : Vacua) (ξ : ℂ) (z : v.Λ → ℂ) (A : Set v.Λ),
      IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) v ∧
      IsLatticeLimit ((zeroRen X).sub s.p s.c s.hp s.hc) v ∧
      MeasurableSet A ∧ (∀ᵐ a ∂v.μ, a ∈ A) ∧
      Oriented v.μ A (fun a => b * z a) δ ∧ Response X s V δ (b^2 * ξ).re ∧
      δ ≤ (b^2 * ξ).re ∧ PairRead X s (b^2 * ξ) ∧
      ∀ a ∈ A, CheckedSector (v.T a) (v.read a V) b (z a) ξ ∧
        Charges.Reconstructed (v.T a) := by
  obtain ⟨_,ξ,_,_,_,low,pair,D,_,G,l,m,z,_,A,meas,full,_,sec,law,_,_,resp,_⟩ := h
  refine ⟨family _ D G,ξ,z,A,l,m,meas,full,law,resp,low,pair,fun a ha => ?_⟩
  have k := (sec a ha).2
  obtain ⟨_,_,_,_,h₀,A₀,_⟩ := k
  exact ⟨(sec a ha).2,Charges.physical A₀ h₀⟩

theorem Completed.zero {fam : CouplingFamily} {a : ℝ} {j l : ℕ} {c : ℕ → ℕ}
    {hc : StrictMono c} (h : Completed fam a j l c hc) : AtZero (fam.tr a) := by
  obtain ⟨p,hp,P,⟨q,e,hq,he,eq⟩,_,_,X,_,⟨s⟩,_,⟨b,V,δ,_,all⟩,_⟩ := h
  have at0 := (all s).zero
  rw [eq] at at0
  exact ⟨p ∘ q ∘ s.p, c ∘ e ∘ s.c, hp.comp (hq.comp s.hp), hc.comp (he.comp s.hc), at0⟩

/-- The existential contains the selected theory and no open leaf assumptions. -/
theorem Completed.target {fam : CouplingFamily} {a : ℝ} {j l : ℕ} {c : ℕ → ℕ}
    {hc : StrictMono c} (h : Completed fam a j l c hc) : PhysicalTarget := by
  obtain ⟨_,_,P,_,grid,_,X,_,existsSel,eq,⟨b,V,δ,plus,all⟩,_,pos⟩ := h
  exact ⟨j,l,P,X,b,V,δ,grid,plus,eq,pos,existsSel,all⟩

theorem inhabited_interval {fam : CouplingFamily} {G : ℕ → ℝ → Prop} {j l : ℕ}
    {c : ℕ → ℕ} {hc : StrictMono c}
    (h : ∀ᵐ a ∂volume.restrict fam.I, a ∈ fam.I ∧ (∀ n, G n a) ∧ Completed fam a j l c hc) :
    PhysicalTarget := by
  have vol : volume.restrict fam.I ≠ 0 := by
    simp [Measure.restrict_eq_zero, Real.volume_Icc, fam.lt]
  haveI : NeBot (ae (volume.restrict fam.I)) := ae_neBot.2 vol
  obtain ⟨a,_,_,p⟩ := h.exists
  exact p.target

def zeroFamily (fam : CouplingFamily) : CouplingFamily where
  lo := fam.lo
  hi := fam.hi
  lt := fam.lt
  tr a := BoundsSplit.massless (fam.tr a)
  a_common := fam.a_common
  side_common := fam.side_common
  rate := fam.rate

theorem on_interval {fam : CouplingFamily} (h : ∀ᵐ a ∂volume.restrict fam.I, AtZero (fam.tr a)) :
    FinalAE ∧ FinalMassless ∧ FinalNonfree := by
  have vol : volume.restrict fam.I ≠ 0 := by
    simp [Measure.restrict_eq_zero, Real.volume_Icc, fam.lt]
  haveI : NeBot (ae (volume.restrict fam.I)) := ae_neBot.2 vol
  obtain ⟨a,p,c,hp,hc,R,v,l,q⟩ := h.exists
  refine ⟨⟨zeroFamily fam,?_⟩,⟨_,R,v,fun _ _ => rfl,l,q.mono fun _ w => w.1⟩,⟨_,R,v,l,q⟩⟩
  refine h.mono fun x hx => ?_
  obtain ⟨p',c',hp',hc',R',v',l',q'⟩ := hx
  exact ⟨p',c',hp',hc',R',v',l',q'.mono fun _ w => w.1⟩

/-- First choose the cutoff and a conull set. Keep the exact
zero-mass application on that same set. -/
theorem of_programme : Assemble Data := by
  intro fam j l K lat hK S C h₀ hI W form h G cond rest
  have costs : Energy.FamilyEstimates S l K C :=
    (EnergyGrid.family_iff form h₀ Recon.partitionHolomorphic Suppliers.familyClosed.flux).mp h
  have f := Suppliers.familyClosed
  obtain ⟨B,w,leaves⟩ := Energy.familyLeaves_of_core S h₀ hI (costs.core lat hK form Recon.partitionHolomorphic)
    f.flux f.moment f.analysis
  have all : ∀ᵐ a ∂volume.restrict (Energy.cut fam h₀ hI).I,
      a ∈ (Energy.cut fam h₀ hI).I ∧ (∀ n, G n a) ∧
        Completed (Energy.cut fam h₀ hI) a j l B.c B.mono := by
    filter_upwards [ae_choice leaves cond] with a good
    obtain ⟨ha,g,p,hp,ch,lower⟩ := good
    obtain ⟨P,fit,X,data⟩ := rest a ha g p B.c hp B.mono ch (w ▸ lower)
    obtain ⟨q,e,hq,he,eq⟩ := fit
    have choice := choice_of_massless eq (ch.sub hq he)
    have lat' := ExplicitLattice.of_massless eq (((lat.explicit a).sub hp B.mono).sub hq he)
    exact ⟨ha,g,p,hp,P,⟨q,e,hq,he,eq⟩,lat',choice,X,data,registered_of_data choice data⟩
  have mass := all.mono fun _ ha => ha.2.2.zero
  exact ⟨inhabited_interval all,⟨B.c,B.mono,all⟩,mass,on_interval (fam := Energy.cut fam h₀ hI) mass⟩

/-- Complete the programme on any one of the selected trajectories.
This step is independent of the proof used to choose the cutoff. -/
theorem data_on_selection (samples : FreeSamples.Samples)
    {fam : CouplingFamily} {j l : ℕ} (lat : Energy.Lattices fam j l)
    {a : ℝ} {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}
    (ch : Energy.Choice ((fam.tr a).sub p c hp hc))
    {P : Programme} (fit : Fitted fam a p c hp hc P)
    {X : LatticeGap.Xi.Auxiliary P} (h : Blueprint X) :
    ∃ P' : Programme, Fitted fam a p c hp hc P' ∧ ∃ Y : LatticeGap.Xi.Auxiliary P', Data Y := by
  obtain ⟨q,e,hq,he,eq⟩ := fit
  obtain ⟨op,D,n,o,a₀,word,after,tests⟩ := h
  have lat' := ExplicitLattice.of_massless eq (((lat.explicit a).sub hp hc).sub hq he)
  have choice := choice_of_massless eq (ch.sub hq he)
  have grid : BoundsSplit.Grid D := lat'.grid a₀
  have u := Suppliers.words grid word
  obtain ⟨G',sw,sm,facts⟩ := UV.functions choice grid u
  have pt := Suppliers.points (after.points G' sw sm)
  have f := facts pt
  obtain ⟨t,chosen,named,supplied⟩ := UV.limits choice Suppliers.fields grid u sw pt f
  have remaining := after.limit G' sw sm t chosen named supplied
  obtain ⟨part,steps⟩ := UV.part_of_facts (P := NameList.withLimit P t) choice Suppliers.discharge Suppliers.small grid
    (u.withLimit t) sw (pt.withLimit t) ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
    chosen named supplied (tests.imp id And.left) samples
    (Suppliers.limit (u.withLimit t) ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩ chosen sw
      choice grid (pt.withLimit t) named (fun _ => rfl) remaining)
  refine ⟨NameList.withLimit P t,⟨q,e,hq,he,eq⟩,auxOf X t,
    ⟨opsOf (P := P) op,G'⟩,D,n,fieldsOf o t,part,?_⟩
  rcases tests with axis | ⟨_,two | price⟩
  · exact Or.inl ⟨steps axis,Or.inl axis,remaining.expand⟩
  · exact Or.inl ⟨Point.two part f.points two,Or.inr two,remaining.expand⟩
  · exact Or.inr ⟨Point.regulator part f.points (fun _ => rfl) price,price⟩

/-- Produce the functions and limit theories before evaluating
the moment tests. The original programme's placeholder limit drops out. -/
theorem from_samples (samples : FreeSamples.Samples) : Assemble Blueprint := by
  intro fam j l K lat hK S C h₀ hI W form h G cond rest
  refine of_programme lat hK S h₀ hI form h cond ?_
  intro a ha g p c hp hc ch lower
  obtain ⟨P,fit,X,w⟩ := rest a ha g p c hp hc ch lower
  exact data_on_selection samples lat ch fit w

/-- Substitute the shorter magnetic test for the pair input of
WordInputs. This is a statement about the original positive margin. -/
theorem pair_single {P : Programme} (X : LatticeGap.Xi.Auxiliary P) :
    MomentTest.Single X 1 ↔ MomentTest.Moments X :=
  MomentTest.single_iff X zero_lt_one

/-- No free-rank hypothesis is needed. -/
theorem conditional : Claim := from_samples FreeSamples.samples

/-- The same conclusion using a direct separating lift of the free
polynomials to invariant raw words. -/
theorem conditional_of_lift (l : FreeSamples.Lift) : Assemble Blueprint :=
  from_samples (FreeSamples.of_lift l)

theorem conditional_of_polynomial (h : FreeSamples.PolynomialTest) : Assemble Blueprint :=
  conditional_of_lift (FreeSamples.lift_of_polynomial h)

theorem conditional_of_finite (h : FreeSamples.FinitePolynomials) : Assemble Blueprint :=
  conditional_of_polynomial (FreeSamples.finite_polynomials.mpr h)

theorem conditional_of_independent (h : FreeSamples.FreeIndependent) : Assemble Blueprint :=
  from_samples (FreeSamples.independent_iff.mp h)

/-- Replace the two energy tests by the current estimates on one
cofinal subsequence of each lattice extraction. The other inputs
and the entire original outcome are unchanged. -/
def CurrentClaim : Prop :=
  ∀ {fam : CouplingFamily} {j l K : ℕ}, Energy.Lattices fam j l → 0 < K →
    ∀ (S : Energy.Disk fam) {C : ℝ} (h₀ : 0 < C) (hI : fam.lo + C < fam.hi)
      {W : ℕ → ℕ → ℂ → ℂ}, Energy.Formulas S W →
    FluxTest.Inputs S l K C →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut fam h₀ hI).I, G n a) →
    (∀ a ∈ (Energy.cut fam h₀ hI).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((fam.tr a).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr a).sub p c hp hc) (fun i N => S.w a (p i) (c N)) →
        ∃ P : Programme, Fitted fam a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, Blueprint X) →
    Outcome (Energy.cut fam h₀ hI) G j l

theorem conditional_of_currents : CurrentClaim := by
  intro fam j l K lat hK S C h₀ hI W form h G cond rest
  exact conditional lat hK S h₀ hI form
    (h.grid form Recon.partitionHolomorphic Suppliers.familyClosed.flux) cond rest

/-- The preselection family now reads only the bare data and
finite lists of centered moments of the two massless laws at zero. -/
def MomentClaim : Prop :=
  ∀ {fam : CouplingFamily} {j l K : ℕ}, Energy.Lattices fam j l → 0 < K →
    ∀ (u : PhysicalSector.Bare fam) {C : ℝ} (h₀ : 0 < C) (hI : fam.lo + C < fam.hi),
    FromMoments.Inputs u l K C →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut fam h₀ hI).I, G n a) →
    (∀ a ∈ (Energy.cut fam h₀ hI).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((fam.tr a).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr a).sub p c hp hc) (fun i N => (u.W (p i) (c N) a).re) →
        ∃ P : Programme, Fitted fam a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, MomentBlueprint X) →
    Outcome (Energy.cut fam h₀ hI) G j l

theorem conditional_of_moments : MomentClaim := by
  intro fam j l K lat hK u C h₀ hI h G cond rest
  exact conditional lat hK u.disk h₀ hI u.formulas
    ((FromMoments.grid_iff u Recon.partitionHolomorphic).mp h) cond (by
      intro a ha good p c hp hc chosen lower
      obtain ⟨P,fit,X,t⟩ := rest a ha good p c hp hc chosen lower
      exact ⟨P,fit,X,(same_blueprint X).mp t⟩)

/-- Same family measurements and conclusion. The programme may use
all the anchored ordinary vacuum estimates on this disk, even a
subtraction chosen after the good coupling and the two sequences. -/
def EveryClaim : Prop :=
  ∀ {fam : CouplingFamily} {j l K : ℕ}, Energy.Lattices fam j l → 0 < K →
    ∀ (u : PhysicalSector.Bare fam) {C : ℝ} (h₀ : 0 < C) (hI : fam.lo + C < fam.hi),
    FromMoments.Inputs u l K C →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut fam h₀ hI).I, G n a) →
    (∀ a ∈ (Energy.cut fam h₀ hI).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((fam.tr a).sub p c hp hc) →
      Subtraction.EveryLower fam u.R a p c hp hc →
        ∃ P : Programme, Fitted fam a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, MomentBlueprint X) →
    Outcome (Energy.cut fam h₀ hI) G j l

theorem conditional_for_all : EveryClaim := by
  intro fam j l K lat hK u C h₀ hI h G cond rest
  have rate := (FromMoments.grid_iff u Recon.partitionHolomorphic).mp h
  have cap := Energy.partitionSize u.formulas Recon.partitionHolomorphic rate.coupling rate.bound
  have fair := Subtraction.ordinary u.formulas cap rate.point
  refine conditional_of_moments lat hK u h₀ hI h cond ?_
  intro a ha good p c hp hc chosen lower
  have inside : a ∈ fam.I := ⟨(le_add_of_nonneg_right h₀.le).trans ha.1,ha.2⟩
  exact rest a ha good p c hp hc chosen
    ((Subtraction.simultaneous fair inside hp hc).mp lower)

/-- Use the finite list of zeros and the raw magnetic comparisons.
There is no prescribed scalar in either set of measurements. -/
def ZeroClaim : Prop :=
  ∀ {fam : CouplingFamily} {j l K : ℕ}, Energy.Lattices fam j l → 0 < K →
    ∀ (d : ZeroGrid.Drive fam) {C : ℝ} (h₀ : 0 < C) (hI : fam.lo + C < fam.hi),
    ZeroGrid.Inputs d l K C →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut fam h₀ hI).I, G n a) →
    (∀ a ∈ (Energy.cut fam h₀ hI).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((fam.tr a).sub p c hp hc) →
      Subtraction.EveryLower fam d.R a p c hp hc →
        ∃ P : Programme, Fitted fam a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, MomentBlueprint X) →
    Outcome (Energy.cut fam h₀ hI) G j l

theorem conditional_of_zeros : ZeroClaim := by
  intro fam j l K lat hK d C h₀ hI h G cond rest
  obtain ⟨L,b,t⟩ := h
  exact conditional_for_all lat hK L.scalar h₀ hI
    ((FromMoments.grid_iff L.scalar Recon.partitionHolomorphic).mpr
      (L.local_iff.mp ⟨b,t⟩)) cond rest

/-- The two energy conclusions are proved from cell measurements
at a sparse set of levels and a linked sign test at bounded deficit. -/
def CalibratedClaim : Prop :=
  ∀ {fam : CouplingFamily} {j l K : ℕ}, Energy.Lattices fam j l → 0 < K →
    ∀ (d : ZeroGrid.Drive fam) {C : ℝ} (h₀ : 0 < C) (hI : fam.lo + C < fam.hi),
    Calibrated.Inputs d l K C →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut fam h₀ hI).I, G n a) →
    (∀ a ∈ (Energy.cut fam h₀ hI).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((fam.tr a).sub p c hp hc) →
      Subtraction.EveryLower fam d.R a p c hp hc →
        ∃ P : Programme, Fitted fam a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, MomentBlueprint X) →
    Outcome (Energy.cut fam h₀ hI) G j l

theorem conditional_of_cells : CalibratedClaim := by
  intro fam j l K lat hK d C h₀ hI h G cond rest
  exact conditional_of_zeros lat hK d h₀ hI (h.zeros Suppliers.familyClosed.flux) cond rest

/-- The grid, bare running, one-step shift and unit rate are now proved
for a concrete class of exact massless lattice trajectories. Only the
lower strip and the first period need the magnetic comparisons. -/
def StripClaim : Prop :=
  ∀ (s : BareRunning.Schedule), s.Measurements →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I, G n a) →
    (∀ a ∈ (Energy.cut s.family s.cost_pos s.fits).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((s.family.tr a).sub p c hp hc) →
      Subtraction.EveryLower s.family s.drive.R a p c hp hc →
        ∃ P : Programme, Fitted s.family a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, MomentBlueprint X) →
    Outcome (Energy.cut s.family s.cost_pos s.fits) G s.j 1

theorem conditional_on_strip : StripClaim := by
  intro s h G cond rest
  exact conditional_of_zeros s.lattices one_pos s.drive s.cost_pos s.fits
    (h.estimates Suppliers.familyClosed.flux) cond rest

def CutoffClaim : Prop :=
  ∀ (s : BareRunning.Schedule), FiniteCell.Inputs s →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I, G n a) →
    (∀ a ∈ (Energy.cut s.family s.cost_pos s.fits).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((s.family.tr a).sub p c hp hc) →
      Subtraction.EveryLower s.family s.drive.R a p c hp hc →
        ∃ P : Programme, Fitted s.family a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, MomentBlueprint X) →
    Outcome (Energy.cut s.family s.cost_pos s.fits) G s.j 1

theorem conditional_of_cutoffs : CutoffClaim := by
  intro s h G cond rest
  exact conditional_of_zeros s.lattices one_pos s.drive s.cost_pos s.fits
    (h.estimates Suppliers.familyClosed.flux) cond rest

/-- At the right nodes use ordinary centered correlations. On the chosen
trajectory use the actual mass-zero one-point functions. -/
def PlainClaim : Prop :=
  ∀ (s : BareRunning.Schedule), FiniteCell.OrdinaryInputs s →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I, G n a) →
    (∀ a ∈ (Energy.cut s.family s.cost_pos s.fits).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((s.family.tr a).sub p c hp hc) →
      Subtraction.EveryLower s.family s.drive.R a p c hp hc →
        ∃ P : Programme, Fitted s.family a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, SiteMean.Recorded X) →
    Outcome (Energy.cut s.family s.cost_pos s.fits) G s.j 1

theorem conditional_of_plain : PlainClaim := by
  intro s h G cond rest
  refine conditional_of_cutoffs s h.inputs cond ?_
  intro a ha g p c hp hc ch lower
  obtain ⟨P,⟨q,e,hq,he,eq⟩,X,w⟩ := rest a ha g p c hp hc ch lower
  have lat := ExplicitLattice.of_massless eq (((s.lattices.explicit a).sub hp hc).sub hq he)
  exact ⟨P,⟨q,e,hq,he,eq⟩,X,SiteMean.recorded X lat w⟩

/-- The ordered coefficients on the large torus include all six
signed contractions of weight-twelve quartic terms. No correction
is imposed on the measured ordinary family or the small torus. -/
def CorrectedClaim : Prop :=
  ∀ (s : BareRunning.Schedule), FiniteCell.OrdinaryInputs s →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I, G n a) →
    (∀ a ∈ (Energy.cut s.family s.cost_pos s.fits).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((s.family.tr a).sub p c hp hc) →
      Subtraction.EveryLower s.family s.drive.R a p c hp hc →
        ∃ P : Programme, Fitted s.family a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, SiteMean.Corrected X) →
    Outcome (Energy.cut s.family s.cost_pos s.fits) G s.j 1

theorem conditional_of_corrected : CorrectedClaim := by
  intro s h G cond rest
  refine conditional_of_cutoffs s h.inputs cond ?_
  intro a ha g p c hp hc ch lower
  obtain ⟨P,⟨q,e,hq,he,eq⟩,X,w⟩ := rest a ha g p c hp hc ch lower
  have lat := ExplicitLattice.of_massless eq (((s.lattices.explicit a).sub hp hc).sub hq he)
  exact ⟨P,⟨q,e,hq,he,eq⟩,X,SiteMean.corrected X lat w⟩

/-- The two rational readings replace both the energy-growth test
and the calibrated current test on the initial family. The selected
programme and the required result are unchanged. -/
def RatioClaim : Prop :=
  ∀ (s : BareRunning.Schedule), RatioTest.Inputs s →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I, G n a) →
    (∀ a ∈ (Energy.cut s.family s.cost_pos s.fits).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((s.family.tr a).sub p c hp hc) →
      Subtraction.EveryLower s.family s.drive.R a p c hp hc →
        ∃ P : Programme, Fitted s.family a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, SiteMean.Corrected X) →
    Outcome (Energy.cut s.family s.cost_pos s.fits) G s.j 1

/-- With the same raw pairs and selections, impose a condition on
the derivative strings of each ordinary polynomial. There is no
separate contact estimate at high weights. -/
def GroupedClaim : Prop :=
  ∀ (s : BareRunning.Schedule), RatioTest.Inputs s →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I, G n a) →
    (∀ a ∈ (Energy.cut s.family s.cost_pos s.fits).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((s.family.tr a).sub p c hp hc) →
      Subtraction.EveryLower s.family s.drive.R a p c hp hc →
        ∃ P : Programme, Fitted s.family a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, SiteMean.Grouped X) →
    Outcome (Energy.cut s.family s.cost_pos s.fits) G s.j 1

/-- Choose the symmetric grouped representatives on the selected
trajectory. The large-torus, magnetic and continuum tests are on
this choice. The contact comparison is a consequence. -/
def JetClaim : Prop :=
  ∀ (s : BareRunning.Schedule), RatioTest.Inputs s →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I, G n a) →
    (∀ a ∈ (Energy.cut s.family s.cost_pos s.fits).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((s.family.tr a).sub p c hp hc) →
      Subtraction.EveryLower s.family s.drive.R a p c hp hc →
        ∃ P : Programme, Fitted s.family a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, SiteMean.Lifted X) →
    Outcome (Energy.cut s.family s.cost_pos s.fits) G s.j 1

/-- The jet choice with no independent axial square. The energy
selection is inherited on the fitted trajectory and supplies the
vacuum condition for the mixed charge argument. -/
def MixedClaim : Prop :=
  ∀ (s : BareRunning.Schedule), RatioTest.Inputs s →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I, G n a) →
    (∀ a ∈ (Energy.cut s.family s.cost_pos s.fits).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((s.family.tr a).sub p c hp hc) →
      Subtraction.EveryLower s.family s.drive.R a p c hp hc →
        ∃ P : Programme, Fitted s.family a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, SiteMean.FromMixed X) →
    Outcome (Energy.cut s.family s.cost_pos s.fits) G s.j 1

/-- On each selection, one bound using a fixed family of ordinary
two-point readings supplies both current spin and the half multiplet.
No coefficients for the multiplet are chosen in the input. -/
def DipoleClaim : Prop :=
  ∀ (s : BareRunning.Schedule), RatioTest.Inputs s →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I, G n a) →
    (∀ a ∈ (Energy.cut s.family s.cost_pos s.fits).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((s.family.tr a).sub p c hp hc) →
      Subtraction.EveryLower s.family s.drive.R a p c hp hc →
        ∃ P : Programme, Fitted s.family a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, SiteMean.Dipoles X) →
    Outcome (Energy.cut s.family s.cost_pos s.fits) G s.j 1

/-- On each selection, one bound on ordinary reflected pairs
also recovers the stress Ward identity beside every word.
The existing supercurrent hypotheses are still needed. -/
def PairClaim : Prop :=
  ∀ (s : BareRunning.Schedule), RatioTest.Inputs s →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I, G n a) →
    (∀ a ∈ (Energy.cut s.family s.cost_pos s.fits).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((s.family.tr a).sub p c hp hc) →
      Subtraction.EveryLower s.family s.drive.R a p c hp hc →
        ∃ P : Programme, Fitted s.family a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, SiteMean.FromPairs X) →
    Outcome (Energy.cut s.family s.cost_pos s.fits) G s.j 1

private theorem ratio_transfer
    (W : ∀ {P : Programme}, LatticeGap.Xi.Auxiliary P → Prop)
    (supply : ∀ {P : Programme} (X : LatticeGap.Xi.Auxiliary P) {j l : ℕ},
      Energy.Choice P.tr → ExplicitLattice P.tr j l → W X → MomentBlueprint X) :
  ∀ (s : BareRunning.Schedule), RatioTest.Inputs s →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I, G n a) →
    (∀ a ∈ (Energy.cut s.family s.cost_pos s.fits).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((s.family.tr a).sub p c hp hc) →
      Subtraction.EveryLower s.family s.drive.R a p c hp hc →
        ∃ P : Programme, Fitted s.family a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, W X) →
    Outcome (Energy.cut s.family s.cost_pos s.fits) G s.j 1 := by
  intro s h G cond rest
  obtain ⟨c,hc,t⟩ := RatioTest.choose h
  let f := Energy.cut s.family s.cost_pos s.fits
  have all : ∀ᵐ a ∂volume.restrict f.I, a ∈ f.I ∧ (∀ n, G n a) ∧ Completed f a s.j 1 c hc := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_all_iff.2 cond,t] with a ha g z
    obtain ⟨p,hp,ch,lower⟩ := z
    obtain ⟨P,fit,X,w⟩ := rest a ha g p c hp hc ch lower
    obtain ⟨q,e,hq,he,eq⟩ := fit
    have lat := ExplicitLattice.of_massless eq (((s.lattices.explicit a).sub hp hc).sub hq he)
    obtain ⟨P',⟨u,v,hu,hv,r⟩,Y,data⟩ :=
      data_on_selection FreeSamples.samples s.lattices ch (P := P) ⟨q,e,hq,he,eq⟩
        ((same_blueprint X).mp (supply X (choice_of_massless eq (ch.sub hq he)) lat w))
    have chosen := choice_of_massless r (ch.sub hu hv)
    have sizes := ExplicitLattice.of_massless r (((s.lattices.explicit a).sub hp hc).sub hu hv)
    exact ⟨ha,g,p,hp,P',⟨u,v,hu,hv,r⟩,sizes,chosen,Y,data,registered_of_data chosen data⟩
  have mass := all.mono fun _ ha => ha.2.2.zero
  exact ⟨inhabited_interval all,⟨c,hc,all⟩,mass,on_interval (fam := f) mass⟩

theorem conditional_of_ratios : RatioClaim :=
  ratio_transfer (fun X => SiteMean.Corrected X) (fun X _ _ _ => SiteMean.corrected X)

theorem conditional_of_grouped : GroupedClaim :=
  ratio_transfer (fun X => SiteMean.Grouped X) (fun X _ _ _ => SiteMean.of_grouped X)

theorem conditional_of_jets : JetClaim :=
  ratio_transfer (fun X => SiteMean.Lifted X) (fun X _ _ _ => SiteMean.of_lift X)

theorem conditional_of_mixed : MixedClaim :=
  ratio_transfer (fun X => SiteMean.FromMixed X) (fun X _ _ => SiteMean.from_mixed X)

theorem conditional_of_dipoles : DipoleClaim :=
  ratio_transfer (fun X => SiteMean.Dipoles X) (fun X _ _ => SiteMean.from_dipoles X)

theorem conditional_of_pairs : PairClaim :=
  ratio_transfer (fun X => SiteMean.FromPairs X) (fun X _ _ => SiteMean.from_pairs X)

/-- Optional relative panels are interchangeable with raw pairs. -/
def PanelClaim : Prop :=
  ∀ (s : BareRunning.Schedule), RatioTest.WithPanels s →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I, G n a) →
    (∀ a ∈ (Energy.cut s.family s.cost_pos s.fits).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((s.family.tr a).sub p c hp hc) →
      Subtraction.EveryLower s.family s.drive.R a p c hp hc →
        ∃ P : Programme, Fitted s.family a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, SiteMean.Corrected X) →
    Outcome (Energy.cut s.family s.cost_pos s.fits) G s.j 1

theorem conditional_of_panels : PanelClaim := by
  intro s h G cond rest
  exact conditional_of_ratios s (RatioTest.interchangeable.mp h) cond rest

end SectorGap

#print axioms SectorGap.data_on_selection
#print axioms SectorGap.conditional_of_ratios
#print axioms SectorGap.conditional_of_grouped
#print axioms SectorGap.conditional_of_jets
#print axioms SectorGap.conditional_of_mixed
#print axioms SectorGap.conditional_of_dipoles
#print axioms SectorGap.conditional_of_pairs
#print axioms SectorGap.conditional_of_panels

#print axioms SectorGap.conditional_of_corrected
#print axioms SectorGap.conditional_of_plain
#print axioms SectorGap.conditional_of_cutoffs
#print axioms SectorGap.conditional_on_strip
#print axioms SectorGap.conditional_of_cells
#print axioms SectorGap.conditional_of_zeros
#print axioms SectorGap.conditional_for_all
#print axioms SectorGap.pair_single
#print axioms SectorGap.conditional_of_currents
#print axioms SectorGap.conditional_of_moments
#print axioms SectorGap.conditional_of_lift
#print axioms SectorGap.conditional_of_polynomial
#print axioms SectorGap.conditional_of_finite
#print axioms SectorGap.conditional_of_independent

#print axioms SectorGap.direct
#print axioms SectorGap.here
#print axioms SectorGap.NamedLimit.apply
#print axioms SectorGap.Application.nonfree
#print axioms SectorGap.Application.zero
#print axioms SectorGap.Application.charged
#print axioms SectorGap.Completed.zero
#print axioms SectorGap.on_interval
#print axioms SectorGap.registered_of_leaves
#print axioms SectorGap.registered_of_data
#print axioms SectorGap.of_smeared
#print axioms SectorGap.of_programme
#print axioms SectorGap.conditional
#print axioms SectorGap.from_samples

#print axioms SectorGap.CheckedSector.lower
#print axioms SectorGap.CheckedSector.registered_on
#print axioms SectorGap.CheckedSector.registered_projected
#print axioms SectorGap.pair_threshold
#print axioms SectorGap.Completed.target
#print axioms SectorGap.inhabited_interval
