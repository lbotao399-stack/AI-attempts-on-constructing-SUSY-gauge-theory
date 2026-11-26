-- SPDX-License-Identifier: Apache-2.0
import OctoberContinuousBlochGrid
import OctoberBareBlochCube

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function Filter Set MeasureTheory YM YM.Lattice YM.RG YM.Precision YM.Wilson YM.Exterior
  YM.Bloch YM.Laurent YM.Stationary YM.Stationary.Audience Matrix
open scoped Topology BigOperators

private abbrev fieldT {G : Gauge} {α : Type} [Fintype α] [DecidableEq α]
    (b : G.ColorIndex) (F : Film (Fslot G) α α) (x : Gaia) :=
  flareY 2 (fun t=>(upperJet (transverseGhost b) (fun _=>F) x t).trace)

private abbrev fieldB {G : Gauge} {α : Type} [Fintype α] [DecidableEq α]
    (b : G.ColorIndex) (F : Film (Fslot G) α α) (x : Gaia) :=
  flareY 2 (fun t=>(lowerJet (transverseGhost b) (fun _=>F) x t).trace)

private abbrev realField (f : Gaia→ℂ) (k : Momentum) := f (exileE.symm (fun i=>(k i).re))

private theorem jet_periods {G : Gauge} {α : Type} [Fintype α] [DecidableEq α]
    (b : G.ColorIndex) (F : Film (Fslot G) α α) {σ : ℝ} (hs : 0<σ) (live : Play F σ)
    (x : Corn Axis) (z : Cover) :
    let k := walk Axis x
    let q := k+reciprocal z
    realField (fieldT b F) q=realField (fieldT b F) k ∧
    realField (fieldB b F) q=realField (fieldB b F) k := by
  intro k q
  have hk : star k=k := by ext1 i; simp [k,walk]
  have rollsK : rolls k q := ⟨z,rfl⟩
  have hq := rollsK.metric hk
  let a : Fslot G := (coord 1,b)
  let d (t : ℝ) := axes (t • step (0:Axis) : Track)
  let site (p : Momentum) := exileE.symm (fun i=>(p i).re)
  have axis (p : Momentum) (realP : star p=p) : axes (exileE (site p))=p := by
    rw [show exileE (site p)=_ from exileE.apply_symm_apply _]
    exact axes_of_real realP
  have inside (p : Momentum) (hp : star p=p) := YM.Work.F07.realStrip σ hs hp
  have avenue (p r : Momentum) (hp : star p=p) (hr : star r=r) : Avenue σ p r :=
    ⟨inside p hp,inside r hr,inside _ (by rw [star_add,hp,hr])⟩
  have sh := live.tab.shifts rollsK (inside _ hk)
  have pair (t : ℝ) :
      (upperJet (transverseGhost b) (fun _=>F) (site q) t).trace =
        (upperJet (transverseGhost b) (fun _=>F) (site k) t).trace ∧
      (lowerJet (transverseGhost b) (fun _=>F) (site q) t).trace =
        (lowerJet (transverseGhost b) (fun _=>F) (site k) t).trace := by
    have hd : star (d t)=d t := axes_real _
    have hn : star (-d t)= -d t := by rw [star_neg,hd]
    have hkd : star (k+d t)=k+d t := by rw [star_add,hk,hd]
    have rkd : rolls (k+d t) (q+d t) := ⟨z,by dsimp only [q]; abel⟩
    have road : Boulevard σ (-d t) (d t) k := ⟨avenue _ _ hn hk,avenue _ _ hd hk,
      inside _ (by simp only [neg_add_cancel,add_zero,hk])⟩
    have arch := (live.arch a a).shifts (rolls.refl _) (rolls.refl _) rollsK road
    have inTab := live.tab.shifts rkd (inside _ hkd)
    have left := (live.spot a).shifts (rolls.refl _) rkd (avenue _ _ hn hkd)
    have right := (live.spot a).shifts (rolls.refl _) rollsK (avenue _ _ hd hk)
    simp only [upperJet,lowerJet,carre,coup,storm,oozeY,springM,boltB,boltA,boomY,heatXp,
      transverseGhost,axis q hq,axis k hk]
    change trace ((F.tab q)⁻¹ * F.arch a a (-d t) (d t) q) = _ ∧
      trace ((F.tab q)⁻¹ * F.spot a (-d t) (q+d t) * (F.tab (q+d t))⁻¹ * F.spot a (d t) q) = _
    rw [←sh,←arch,←inTab,←left,←right]
    exact ⟨rfl,rfl⟩
  exact ⟨congrArg (flareY 2) (funext fun t=>(pair t).1),congrArg (flareY 2) (funext fun t=>(pair t).2)⟩

private theorem grid_both {G : Gauge} {α : Type} [Fintype α] [DecidableEq α]
    (u : α) (b : G.ColorIndex) (μ σ : ℝ) (hm : 0<μ) (hs : 0<σ)
    (F : Film (Fslot G) α α) (live : Play F σ)
    (tab : ∀ x : Track,F.tab (axes x)=throne μ (axes x) • 1)
    (m : ℕ→Side) (grow : Tendsto (fun i=>(m i).val) atTop atTop) :
    let row (f : Gaia→ℂ) := Tendsto (fun i=>(shop (m i) (realField f)).re) atTop
      (𝓝 (cartWeight*(∫ x in boundsEarth,(f x).re)))
    row (fieldT b F) ∧ row (fieldB b F) := by
  intro row
  have basis : Continuous (exileE.symm : Track→Gaia) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.continuous
  have trans (f : Gaia→ℂ) (smooth : Continuous f)
      (periodic : ∀ x z,realField f (walk Axis x+reciprocal z)=realField f (walk Axis x)) : row f := by
    have evaluate (x : Track) : realField f (axes x)=f (exileE.symm x) := rfl
    have limit := continuous_bloch_grid (realField f) periodic (smooth.comp basis) m grow
    have cube (x : Gaia) : realField f (axes (exileE x))=f x := by rw [evaluate,exileE.symm_apply_apply]
    simp_rw [cube] at limit
    have result := Complex.continuous_re.continuousAt.tendsto.comp limit
    change Tendsto _ _ (𝓝 (((cartWeight:ℂ)*(∫ x in boundsEarth,f x)).re)) at result
    have re : (∫ x in boundsEarth,(f x).re)=(∫ x in boundsEarth,f x).re := integral_re (astute f smooth)
    rw [Complex.re_ofReal_mul,← re] at result
    exact result
  have cf := bare_jet_continuity u b μ σ hm hs F live tab
  exact ⟨trans _ cf.1 (fun x z=>(jet_periods b F hs live x z).1),
    trans _ cf.2 (fun x z=>(jet_periods b F hs live x z).2)⟩

/-- The actual transverse Taylor traces on the source grid converge at each positive
    regulator and along every diverging sequence of lattice sides. -/
theorem bare_fixed_mass_grid {G : Gauge} {H : Jar G} {σ M : ℝ} (b : G.ColorIndex)
    (hs : 0<σ) (fees : H.fees σ M) (bare : H.grey) (μ : ℝ) (hm : 0<μ) (small : μ≤1)
    (m : ℕ→Side) (grow : Tendsto (fun i=>(m i).val) atTop atTop) :
    let S := transverseGhost b
    let bv (x : Gaia) := flareY 2 (fun t=>(lowerJet S (fun _=>massif G μ H.cast) x t).trace)
    let bg := regulatedGhostJet b μ
    let tv (x : Gaia) := flareY 2 (fun t=>(upperJet S (fun _=>massif G μ H.cast) x t).trace)
    let tg (x : Gaia) := flareY 2 (fun t=>(upperJet S (fun _=>coring G μ) x t).trace)
    let row (f : Gaia→ℂ) := Tendsto (fun i=>(shop (m i) (fun k=>f (exileE.symm (fun j=>(k j).re)))).re) atTop
      (𝓝 (cartWeight*(∫ x in boundsEarth,(f x).re)))
    row bv ∧ row bg ∧ row tv ∧ row tg := by
  intro S bv bg tv tg row
  let τ := min σ (μ*(1/128:ℝ))
  have width : 0<τ := lt_min hs (by positivity)
  have v := grid_both (coord 1,b) b μ τ hm width (massif G μ H.cast)
    (massif_green hm small (min_le_right ..) (fees.live.mono (min_le_left ..)))
    (fun k => (bare_final_symbols hs fees bare hm small (YM.Work.F07.realStrip _ width (axes_real k))).1) m grow
  have g := grid_both (vac,b) b μ _ hm (by positivity) (coring G μ) (flake hm small)
    (fun k=> (bare_final_symbols hs fees bare hm small (YM.Work.F07.realStrip _ width (axes_real k))).2) m grow
  exact ⟨v.2,g.2,v.1,g.1⟩

/-- Take infinite side at each positive mass, then take the mass to zero. The
    inner grid already includes its source finite-volume normalization. -/
theorem bare_ordered_grid_logarithms {G : Gauge} {H : Jar G} {σ M : ℝ} (b : G.ColorIndex)
    (hs : 0<σ) (fees : H.fees σ M) (bare : H.grey) (simple : G.Simple)
    (m : ℕ→Side) (grow : Tendsto (fun i=>(m i).val) atTop atTop) :
    let S := transverseGhost b
    let bv (μ : ℝ) (x : Gaia) := flareY 2 (fun t=>(lowerJet S (fun _=>massif G μ H.cast) x t).trace)
    let bg (μ : ℝ) := regulatedGhostJet b μ
    let tv (μ : ℝ) (x : Gaia) := flareY 2 (fun t=>(upperJet S (fun _=>massif G μ H.cast) x t).trace)
    let tg (μ : ℝ) (x : Gaia) := flareY 2 (fun t=>(upperJet S (fun _=>coring G μ) x t).trace)
    let grid (f : ℝ→Gaia→ℂ) (μ : ℝ) (i : ℕ) := (shop (m i) (fun k=>f μ (exileE.symm (fun j=>(k j).re)))).re
    let paid (w : ℝ) (f : ℝ→Gaia→ℂ) (c : ℝ) := Tendsto
      (fun μ:ℝ=> w*limUnder atTop (grid f μ)/Real.log μ⁻¹) (𝓝[>] 0) (𝓝 c)
    paid (-(1/4)) bv (-10*G.casimir/(24*Real.pi^2)) ∧
    paid (1/2) bg (-G.casimir/(24*Real.pi^2)) ∧ paid 1 tv 0 ∧ paid 1 tg 0 ∧
    Tendsto (fun μ:ℝ=>limUnder atTop (fun i=>(1/4:ℝ)*grid tv μ i-(1/2:ℝ)*grid tg μ i)/Real.log μ⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
  intro S bv bg tv tg grid paid
  let cube (f : ℝ→Gaia→ℂ) (μ : ℝ) := cartWeight*(∫ x in boundsEarth,(f μ x).re)
  let fixed (f : ℝ→Gaia→ℂ) (μ : ℝ) := Tendsto (grid f μ) atTop (𝓝 (cube f μ))
  have rows (μ : ℝ) (hm : 0<μ) (small : μ≤1) : fixed bv μ ∧ fixed bg μ ∧ fixed tv μ ∧ fixed tg μ :=
    bare_fixed_mass_grid b hs fees bare μ hm small m grow
  have localMass : ∀ᶠ μ in 𝓝[>] (0:ℝ), 0<μ ∧ μ≤1 := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0),
      (eventually_le_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with μ hm small
    exact ⟨hm,small⟩
  have transfer (w : ℝ) (f : ℝ→Gaia→ℂ) (c : ℝ) (row : ∀ μ,0<μ → μ≤1 → fixed f μ)
      (outer : Tendsto (fun μ:ℝ=>(w*cartWeight)*(∫ x in boundsEarth,(f μ x).re)/Real.log μ⁻¹)
        (𝓝[>] 0) (𝓝 c)) : paid w f c := by
    apply outer.congr'
    filter_upwards [localMass] with μ hμ
    rw [(row μ hμ.1 hμ.2).limUnder_eq]
    dsimp only [cube]
    ring
  obtain ⟨vb,gb,vt,gt,_⟩ := bare_bloch_cube b hs fees bare simple
  have one : paid 1 tv 0 := transfer 1 tv 0 (fun μ h s=>(rows μ h s).2.2.1) (by simpa only [one_mul] using vt)
  have two : paid 1 tg 0 := transfer 1 tg 0 (fun μ h s=>(rows μ h s).2.2.2) (by simpa only [one_mul] using gt)
  refine ⟨transfer _ _ _ (fun μ h s=>(rows μ h s).1) ?_,
    transfer _ _ _ (fun μ h s=>(rows μ h s).2.1) ?_,one,two,?_⟩
  · rwa [show -(1/4:ℝ)*cartWeight= -(cartWeight/4) by ring]
  · rwa [show (1/2:ℝ)*cartWeight=cartWeight/2 by ring]
  have combined := (one.const_mul (1/4:ℝ)).sub (two.const_mul (1/2:ℝ))
  rw [mul_zero,mul_zero,sub_zero] at combined
  apply combined.congr'
  filter_upwards [localMass] with μ hμ
  obtain ⟨_,_,l,r⟩ := rows μ hμ.1 hμ.2
  have pair := (l.const_mul (1/4:ℝ)).sub (r.const_mul (1/2:ℝ))
  rw [pair.limUnder_eq,l.limUnder_eq,r.limUnder_eq]
  ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_fixed_mass_grid
#print axioms OctoberRecovery.Stationary.bare_ordered_grid_logarithms
