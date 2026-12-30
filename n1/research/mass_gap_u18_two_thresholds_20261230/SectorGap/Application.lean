import SectorGap.Contract
import SectorGap.Suppliers
import SectorGap.FreeClosed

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
  have a := named_via Suppliers.discharge choice l direct rest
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

/-- Produce the functions and limit theories before evaluating
the moment tests. The original programme's placeholder limit drops out. -/
theorem from_samples (samples : FreeSamples.Samples) : Assemble Blueprint := by
  intro fam j l K lat hK S C h₀ hI W form h G cond rest
  refine of_programme lat hK S h₀ hI form h cond ?_
  intro a ha g p c hp hc ch lower
  obtain ⟨P,⟨q,e,hq,he,eq⟩,X,op,D,n,o,a₀,word,after,tests⟩ := rest a ha g p c hp hc ch lower
  have lat' := ExplicitLattice.of_massless eq (((lat.explicit a).sub hp hc).sub hq he)
  have choice := choice_of_massless eq (ch.sub hq he)
  have grid : BoundsSplit.Grid D := lat'.grid a₀
  have u := Suppliers.words grid word
  obtain ⟨G',sw,sm,facts⟩ := UV.functions choice grid u
  have pt := Suppliers.points (after.points G' sw sm)
  have f := facts pt
  obtain ⟨t,chosen,named,supplied⟩ := UV.limits choice Suppliers.fields grid u sw pt f
  have remaining := after.limit G' sw sm t chosen named supplied
  have part := UV.part_of_facts (P := NameList.withLimit P t) choice Suppliers.discharge Suppliers.small grid
    (u.withLimit t) sw (pt.withLimit t) ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
    chosen named supplied (tests.imp id And.left) samples
    (Suppliers.limit (u.withLimit t) ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩ chosen sw
      choice grid (pt.withLimit t) named (fun _ => rfl) remaining)
  refine ⟨NameList.withLimit P t,⟨q,e,hq,he,eq⟩,auxOf X t,
    ⟨opsOf (P := P) op,G'⟩,D,n,fieldsOf o t,part,?_⟩
  rcases tests with axis | ⟨_,two | price⟩
  · have steps := axis.running (E := ⟨opsOf (P := P) op,G'⟩) (fixed_period part)
      ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
    exact Or.inl ⟨steps,Or.inl axis,remaining.expand⟩
  · exact Or.inl ⟨Point.two part f.points two,Or.inr two,remaining.expand⟩
  · exact Or.inr ⟨Point.regulator part f.points (fun _ => rfl) price,price⟩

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

end SectorGap

#print axioms SectorGap.conditional_of_lift
#print axioms SectorGap.conditional_of_polynomial
#print axioms SectorGap.conditional_of_finite
#print axioms SectorGap.conditional_of_independent

#print axioms SectorGap.direct
#print axioms SectorGap.here
#print axioms SectorGap.NamedLimit.apply
#print axioms SectorGap.Application.nonfree
#print axioms SectorGap.Application.zero
#print axioms SectorGap.Completed.zero
#print axioms SectorGap.on_interval
#print axioms SectorGap.registered_of_leaves
#print axioms SectorGap.registered_of_data
#print axioms SectorGap.of_smeared
#print axioms SectorGap.of_programme
#print axioms SectorGap.conditional
#print axioms SectorGap.from_samples

#print axioms SectorGap.CheckedSector.lower
#print axioms SectorGap.pair_threshold
#print axioms SectorGap.Completed.target
#print axioms SectorGap.inhabited_interval
