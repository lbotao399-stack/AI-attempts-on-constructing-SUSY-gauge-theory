-- SPDX-License-Identifier: Apache-2.0
import OctoberBareVectorLogarithm

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function Filter Set Metric MeasureTheory YM YM.Lattice YM.RG YM.Precision YM.Wilson YM.Exterior
  YM.Bloch YM.Laurent YM.Stationary YM.Stationary.Audience Matrix
open YM.WilsonStartup.Design YM.Push.Uniform
open scoped Topology ContDiff BigOperators

private theorem bare_trial {G : Gauge} {H : Jar G} {σ M : ℝ}
    (hσ : 0 < σ) (fees : H.fees σ M) (grey : H.grey)
    (μ : ℝ) (pos : 0<μ) (small : μ≤1) (b : G.ColorIndex) :
    ∃ p : Orion H σ 1 1 0, p.μ=μ ∧ p.a=b ∧ (p.l.combine H).cast=H.cast := by
  let Z : Jar G := ⟨0,0,0⟩
  have join : Z.combine H=H := by cases H; simp [Z,Jar.combine]
  have zfee : Z.fees σ 0 := by
    refine ⟨fun _ _ => ?_,fun _ _ => ?_,fun _ _ => ?_⟩ <;> change Firm σ 0 (fun _ => (0:ℂ)) <;> simpa using Firm.const hσ (0:ℂ)
  have soft : Z.soft 3 := by
    refine ⟨fun _ _ _ => ?_,fun _ _ _ => ?_,fun _ _ _ => ?_⟩ <;> exact Asymptotics.isBigO_zero _ _
  let η := min σ (μ*(1/128:ℝ))
  have hη : 0<η := lt_min hσ (by positivity)
  obtain ⟨A,_,bounds⟩ := bound_arbitrary firstClip G (by rfl) 1 zero_lt_one
  have bound := bounds A le_rfl 0 le_rfl
  have floor := fun n => level firstClip (by rfl) n (le_refl 1) (le_refl 1)
  have tk (n : Side) : Ticket H.cast (fineFlare firstClip (top G firstClip) (m:=n)) := by
    have eqn : intended firstClip (top G firstClip) (m:=n) = WilsonQ G n := by
      funext x
      rw [intended,WilsonQ,main_top firstClip _ (by rfl)]
      simp [diff,bulk,firstClip]
    exact Jar.cast_book fees n (eqn ▸ grey n) bound
  have metric : (bed firstClip).metric.strip η 1 := spike_strip 1 1 η (by simp)
  have play := fees.live.mono (min_le_left σ (μ*(1/128:ℝ)))
  have house : HouseWord G (bed firstClip) firstClip 1 1 η 1 μ H.cast :=
    ⟨play,metric,⟨pos,small⟩,min_le_right ..,hη,
      massifTabs play walentes (fun k => tk (walent k)) bound (floor 1)
        (fun k => floor (walent k)) (attached firstClip) (fun _ => top_sworn firstClip (by rfl))
        metric pos small (min_le_right ..) hη,floor,zero_lt_one⟩
  exact ⟨⟨η,μ,b,bed firstClip,firstClip,Z,join.symm ▸ house,zfee,soft⟩,rfl,rfl,congrArg Jar.cast join⟩

private def tad {G : Gauge} {α : Type} [Fintype α] [DecidableEq α]
    (b : G.ColorIndex) (F : Film (Fslot G) α α) (x : Gaia) :=
  flareY 2 (fun t=>(upperJet (transverseGhost b) (fun _=>F) x t).trace)

private def bub {G : Gauge} {α : Type} [Fintype α] [DecidableEq α]
    (b : G.ColorIndex) (F : Film (Fslot G) α α) (x : Gaia) :=
  flareY 2 (fun t=>(lowerJet (transverseGhost b) (fun _=>F) x t).trace)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 500000 in
private theorem both_jets {G : Gauge} {H : Jar G} {σ M : ℝ}
    (hs : 0<σ) (fees : H.fees σ M) (bare : H.grey) :
    ∃ A : ℝ, 0≤A ∧ ∀ μ,0<μ → μ≤1 → ∀ (b : G.ColorIndex) (x : Gaia), x∈boundsEarth →
    let cap := A/(‖x‖+μ)^4
    let V := massif G μ H.cast
    let Q := coring G μ
    ‖tad b V x‖≤cap ∧ ‖bub b V x‖≤cap ∧ ‖tad b Q x‖≤cap ∧ ‖bub b Q x‖≤cap := by
  let f (i : Hstar H σ 1 1 0) := i
  let X := Looming f
  let K := BundleS f
  let T := (flay ∘ X.lens)+K.μ
  have live := getReals (Bundled f) bare fees hs (Looms f) zero_lt_one
    (fun i=> (f i).p.a) (fun _=>rfl) (fun _=>rfl)
  have lower i : 0<T i := live.first.2.2.2.lower i
  obtain ⟨a,ha,ta⟩ := Fleet.focus_bill live.first.bubbleHV.1 lower
  obtain ⟨b,hb,ba⟩ := live.first.bubbleControl
  obtain ⟨c,hc,tc⟩ := Fleet.focus_bill live.spare.bubbleHV.1 lower
  obtain ⟨d,hd,bc⟩ := live.spare.bubbleControl
  let A := a+b+c+d
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  intro μ hm hμ col x box cap V Q
  obtain ⟨p,pm,pb,ph⟩ := bare_trial hs fees bare μ hm hμ col
  let i : Hstar H σ 1 1 0 := ⟨exileE x,p,cradleFront _ box⟩
  have q (u : ℝ) (hu : u≤A) : u/(T i)^4 ≤ A/(‖x‖+μ)^4 := by
    change u/(‖x‖+p.μ)^4 ≤ _
    rw [pm]
    exact div_le_div_of_nonneg_right hu (by positivity)
  have transform (u : ℝ) : u*((T^2)⁻¹ i)/T i^2 = u/T i^4 := by
    change u*((T i)^2)⁻¹/T i^2=_
    ring
  have tV := (ta i).trans_eq (transform a)
  have bV := ba i
  have tQ := (tc i).trans_eq (transform c)
  have bQ := bc i
  have bounds := And.intro (tV.trans (q a (by dsimp only [A]; linarith)))
    (And.intro (bV.trans (q b (by dsimp only [A]; linarith)))
    (And.intro (tQ.trans (q c (by dsimp only [A]; linarith))) (bQ.trans (q d (by dsimp only [A]; linarith)))))
  simp only [tad,bub,transverseGhost,upperJet,lowerJet,carre,coup,oozeY,storm,springM,boltB,boltA,
    boomY,heatXp,atopY,distaff,membrana,Skuta.useJar,BundleS,Looming,i,f,pm,pb,ph,V,Q,cap,massif,coring] at bounds ⊢
  exact bounds

private theorem jets_continuous {G : Gauge} {α : Type} [Fintype α] [DecidableEq α]
    (u : α) (b : G.ColorIndex) (μ σ : ℝ) (mass : 0<μ) (hs : 0<σ)
    (F : Film (Fslot G) α α) (live : Play F σ)
    (tab : ∀ x : Track,F.tab (axes x) = throne μ (axes x) • 1) :
    Continuous (tad b F) ∧ Continuous (bub b F) := by
  let a : Fslot G := (coord 1,b)
  let W (k : Track) := (F.tab (axes k)) u u
  have eqW (k : Track) : W k=throne μ (axes k) := by dsimp only [W]; rw [tab]; simp
  have nz (k : Track) : W k≠0 := by
    rw [eqW]
    exact norm_pos_iff.mp ((mul_pos (by norm_num) (peb_pos _ mass)).trans_le (throne_pays (axes_real _) mass))
  have weight : ContDiff ℝ ω W := contDiff_iff_contDiffAt.mpr fun k => (live.tab.craft hs k u u).contDiffAt
  have coords : ContDiff ℝ ω (exileE : Gaia → Track) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).contDiff
  let r (z : ℝ×Gaia) := exileE z.2
  let p (z : ℝ×Gaia) : Track := z.1 • step (0:Axis)
  have rs : ContDiff ℝ ω r := coords.comp contDiff_snd
  have ps : ContDiff ℝ ω p := contDiff_fst.smul contDiff_const
  have inv (k : Track) : (F.tab (axes k))⁻¹=(W k)⁻¹ • 1 := by
    rw [tab,← eqW,inverse_stamp _ (nz k)]
  have trans (h : ℝ×Gaia →ℂ) (s : ContDiff ℝ ω h) :
      Continuous (fun x:Gaia => flareY 2 (fun t:ℝ=> h (t,x))) := by
    have jet (x : Gaia) : flareY 2 (fun t:ℝ=>h (t,x))=plunge (plunge h) (0,x) := by rw [plunge_dive]; rfl
    simp_rw [jet]
    exact (plunge_green _ (plunge_green _ s)).continuous.comp (continuous_const.prodMk continuous_id)
  have fac : ContDiff ℝ ω (fun z => (W (r z))⁻¹) := (weight.comp rs).inv (fun z=> nz _)
  constructor
  · let h (z : ℝ×Gaia) := (W (r z))⁻¹*trace (ashR F a (p z,r z))
    have raw : ContDiff ℝ ω (fun z=>trace (ashR F a z)) := contDiff_iff_contDiffAt.mpr (fun z =>
      ContDiffAt.sum (s:=Finset.univ) (f:=fun i z=> ashR F a z i i) (n:=ω)
        (fun i _ => (archiveR live hs z a i i).contDiffAt))
    have val (x : Gaia) (t : ℝ) : (upperJet (transverseGhost b) (fun _=>F) x t).trace=h (t,x) := by
      simp only [upperJet,carre,storm,oozeY,springM,transverseGhost,inv,Matrix.smul_mul,
        Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]
      rfl
    change Continuous (fun x:Gaia=>flareY 2 (fun t=>(upperJet (transverseGhost b) (fun _=>F) x t).trace))
    simp_rw [val]
    exact trans h (fac.mul (raw.comp (ps.prodMk rs)))
  · let rs1 z := r z+p z
    let B (z : ℝ×Gaia) := ashQ F a (-(p z),rs1 z)
    let C (z : ℝ×Gaia) := ashQ F a (p z,r z)
    let h (z : ℝ×Gaia) := ((W (r z))⁻¹*(W (rs1 z))⁻¹)*trace (B z*C z)
    have rs1s : ContDiff ℝ ω rs1 := rs.add ps
    have spot (i j : α) : ContDiff ℝ ω (fun z=> ashQ F a z i j) :=
      contDiff_iff_contDiffAt.mpr fun z=> ((live.spot a).windowR hs z i j).contDiffAt
    have prod : ContDiff ℝ ω (fun z=>trace (B z*C z)) := by
      apply ContDiff.sum (s:=Finset.univ) (f:=fun i z=>(B z*C z) i i)
      intro i _
      simp only [Matrix.mul_apply]
      exact ContDiff.sum (fun j _=> ((spot i j).comp (ps.neg.prodMk rs1s)).mul ((spot j i).comp (ps.prodMk rs)))
    have val (x : Gaia) (t : ℝ) : (lowerJet (transverseGhost b) (fun _=>F) x t).trace=h (t,x) := by
      simp only [lowerJet,carre,coup,storm,boomY,boltA,boltB,heatXp,transverseGhost,
        ← axes_solid,inv,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
        smul_smul,Matrix.trace_smul,smul_eq_mul]
      dsimp only [h,B,C,rs1,r,p,ashQ,a]
      rw [axes_flip]
      ring
    change Continuous (fun x:Gaia=>flareY 2 (fun t=>(lowerJet (transverseGhost b) (fun _=>F) x t).trace))
    simp_rw [val]
    exact trans h ((fac.mul ((weight.comp rs1s).inv (fun z=>nz _))).mul prod)

/-- One constant controls all four individual traces on the full cell for every
    regulator and color of the same bare-jar family. -/
theorem bare_all_cell_jet_bounds {G : Gauge} {H : Jar G} {σ M : ℝ}
    (hs : 0<σ) (fees : H.fees σ M) (bare : H.grey) :
    ∃ A : ℝ, 0≤A ∧ ∀ μ,0<μ → μ≤1 → ∀ (b : G.ColorIndex) (x : Gaia), x∈boundsEarth →
    let S := transverseGhost b
    let cap := A/(‖x‖+μ)^4
    let V := massif G μ H.cast
    let Q := coring G μ
    ‖flareY 2 (fun t=>(upperJet S (fun _=>V) x t).trace)‖≤cap ∧
    ‖flareY 2 (fun t=>(lowerJet S (fun _=>V) x t).trace)‖≤cap ∧
    ‖flareY 2 (fun t=>(upperJet S (fun _=>Q) x t).trace)‖≤cap ∧
    ‖regulatedGhostJet b μ x‖≤cap := both_jets hs fees bare

/-- Fixed-regulator joint-momentum regularity on the whole real section. -/
theorem bare_jet_continuity {G : Gauge} {α : Type} [Fintype α] [DecidableEq α]
    (u : α) (b : G.ColorIndex) (μ σ : ℝ) (mass : 0<μ) (hs : 0<σ)
    (F : Film (Fslot G) α α) (live : Play F σ)
    (tab : ∀ x : Track,F.tab (axes x) = throne μ (axes x) • 1) :
    Continuous (fun x:Gaia=>flareY 2 (fun t=>(upperJet (transverseGhost b) (fun _=>F) x t).trace)) ∧
    Continuous (fun x:Gaia=>flareY 2 (fun t=>(lowerJet (transverseGhost b) (fun _=>F) x t).trace)) :=
  jets_continuous u b μ σ mass hs F live tab

private theorem cube_difference (f : Gaia→ℝ) (μ A : ℝ) (hm : 0<μ) (small : μ≤1) (hA : 0≤A)
    (cont : Continuous f) (bound : ∀ x∈boundsEarth, ‖f x‖≤A/(‖x‖+μ)^4) :
    |(∫ x in boundsEarth,f x)-(∫ x in orbShell μ,f x)| ≤
      A*(Real.pi^2/2 + volume.real boundsEarth) := by
  let B := closedBall (0:Gaia) 1
  let U := closedBall (0:Gaia) μ
  let Q := boundsEarth \ B
  have inc : B⊆boundsEarth := fun _ hx=> orbs (by simpa [B] using hx)
  have inc2 : U⊆B := closedBall_subset_closedBall small
  have iF : IntegrableOn f boundsEarth volume :=
    (cont.continuousOn.integrableOn_compact (isCompact_closedBall (0:Gaia) (2*Real.pi))).mono_set
      (fun _ hx=>earth_bounded _ hx)
  have iB := iF.mono_set inc
  have a (x : Gaia) (hx : x∈U) : ‖f x‖≤A/μ^4 :=
    (bound x (inc (inc2 hx))).trans (div_le_div_of_nonneg_left hA (pow_pos hm 4)
      (pow_le_pow_left₀ hm.le (le_add_of_nonneg_left (norm_nonneg _)) 4))
  have iU : ‖∫ x in U,f x‖≤A*(Real.pi^2/2) := by
    apply (norm_setIntegral_le_of_norm_le_const (isCompact_closedBall ..).measure_lt_top a).trans_eq
    rw [solidGaia hm.le]
    field_simp
  have o (x : Gaia) (hx : x∈Q) : ‖f x‖≤A := by
    have one : 1≤‖x‖ := le_of_lt (lt_of_not_ge (fun h=>hx.2 (by simpa [B] using h)))
    exact (bound x hx.1).trans (div_le_self hA (one_le_pow₀ (by linarith)))
  have outer : Q ⊆ boundsEarth := sdiff_subset
  have iQ : ‖∫ x in Q,f x‖≤A*volume.real boundsEarth :=
    (norm_setIntegral_le_of_norm_le_const ((measure_mono outer).trans_lt (lt_top_iff_ne_top.2 earth_oaks)) o).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono outer earth_oaks) hA)
  have e1 : (∫ x in Q, f x)=(∫ x in boundsEarth,f x)-(∫ x in B,f x) :=
    setIntegral_sdiff measurableSet_closedBall iF inc
  have e2 : (∫ x in orbShell μ,f x)=(∫ x in B,f x)-(∫ x in U,f x) := by
    rw [shell_def]
    exact setIntegral_sdiff measurableSet_closedBall iB inc2
  rw [← Real.norm_eq_abs,show (∫ x in boundsEarth,f x)-(∫ x in orbShell μ,f x)=
    (∫ x in Q,f x)+(∫ x in U,f x) by rw [e1,e2]; ring]
  exact (norm_add_le ..).trans ((add_le_add iQ iU).trans_eq (by ring))

private theorem lift_log (f : ℝ→Gaia→ℝ) (w c A : ℝ) (hA : 0≤A)
    (hc : ∀ μ,0<μ → μ≤1 → Continuous (f μ))
    (bound : ∀ μ,0<μ → μ≤1 → ∀ x∈boundsEarth, ‖f μ x‖≤A/(‖x‖+μ)^4)
    (base : Tendsto (fun μ:ℝ => w*(∫ x in orbShell μ,f μ x)/Real.log μ⁻¹) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun μ:ℝ => w*(∫ x in boundsEarth,f μ x)/Real.log μ⁻¹) (𝓝[>] 0) (𝓝 c) := by
  let L (μ : ℝ) := Real.log μ⁻¹
  have growth : Tendsto L (𝓝[>] 0) atTop := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  apply base.congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) _
    (growth.const_div_atTop (|w| *(A*(Real.pi^2/2+volume.real boundsEarth))))
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0),
    (eventually_le_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,
    growth.eventually_gt_atTop 0] with μ hm small hl
  rw [Real.dist_eq,abs_sub_comm,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos hl]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cube_difference _ μ A hm small hA (hc μ hm small) (bound μ hm small)) (abs_nonneg _)) hl.le

/-- Full Brillouin cube coefficients of the two original jet traces and their
    determinant-weighted tadpole. The fixed bare jar is independent of μ. -/
theorem bare_bloch_cube {G : Gauge} {H : Jar G} {σ M : ℝ} (b : G.ColorIndex)
    (hs : 0<σ) (fees : H.fees σ M) (bare : H.grey) (simple : G.Simple) :
    let S := transverseGhost b
    let bv (μ : ℝ) (x : Gaia) := flareY 2 (fun t=>(lowerJet S (fun _=>massif G μ H.cast) x t).trace)
    let bg (μ : ℝ) (x : Gaia) := regulatedGhostJet b μ x
    let tv (μ : ℝ) (x : Gaia) := flareY 2 (fun t=>(upperJet S (fun _=>massif G μ H.cast) x t).trace)
    let tg (μ : ℝ) (x : Gaia) := flareY 2 (fun t=>(upperJet S (fun _=>coring G μ) x t).trace)
    let paid (w : ℝ) (f : ℝ→Gaia→ℂ) (c : ℝ) :=
      Tendsto (fun μ:ℝ=>w*(∫ x in boundsEarth,(f μ x).re)/Real.log μ⁻¹) (𝓝[>] 0) (𝓝 c)
    paid (-(cartWeight/4)) bv (-10*G.casimir/(24*Real.pi^2)) ∧
    paid (cartWeight/2) bg (-G.casimir/(24*Real.pi^2)) ∧
    paid cartWeight tv 0 ∧ paid cartWeight tg 0 ∧
    paid cartWeight (fun μ x=>(1/4:ℂ)*tv μ x-(1/2:ℂ)*tg μ x) 0 := by
  intro S bv bg tv tg paid
  obtain ⟨A,hA,cap⟩ := both_jets hs fees bare
  have sv (μ : ℝ) (hm : 0<μ) (small : μ≤1) : Continuous (tv μ) ∧ Continuous (bv μ) := by
    let τ := min σ (μ*(1/128:ℝ))
    have width : 0<τ := lt_min hs (by positivity)
    exact jets_continuous (coord 1,b) b μ τ hm width (massif G μ H.cast)
      (massif_green hm small (min_le_right ..) (fees.live.mono (min_le_left ..)))
      (fun k => (bare_final_symbols hs fees bare hm small (YM.Work.F07.realStrip _ width (axes_real k))).1)
  have sg (μ : ℝ) (hm : 0<μ) (small : μ≤1) : Continuous (tg μ) ∧ Continuous (bg μ) :=
    jets_continuous (vac,b) b μ _ hm (by positivity) (coring G μ) (flake hm small)
      (fun k=> (bare_final_symbols hs fees bare hm small
        (YM.Work.F07.realStrip _ (lt_min hs (by positivity)) (axes_real k))).2)
  let T (μ : ℝ) (x : Gaia) := (1/4:ℂ)*tv μ x-(1/2:ℂ)*tg μ x
  have st (μ : ℝ) (hm : 0<μ) (small : μ≤1) : Continuous (T μ) :=
    (continuous_const.mul (sv μ hm small).1).sub (continuous_const.mul (sg μ hm small).1)
  have all (μ : ℝ) (hm : 0<μ) (small : μ≤1) (x : Gaia) (hx : x∈boundsEarth) :
      let price := A/(‖x‖+μ)^4
      ‖tv μ x‖≤price ∧ ‖bv μ x‖≤price ∧ ‖tg μ x‖≤price ∧ ‖bg μ x‖≤price :=
    cap μ hm small b x hx
  have combined (μ : ℝ) (hm : 0<μ) (small : μ≤1) (x : Gaia) (hx : x∈boundsEarth) :
      ‖T μ x‖≤A/(‖x‖+μ)^4 := by
    obtain ⟨one,_,two,_⟩ := all μ hm small x hx
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,show ‖(1/4:ℂ)‖=(1/4:ℝ) by norm_num,
      show ‖(1/2:ℂ)‖=(1/2:ℝ) by norm_num]
    nlinarith only [one,two,norm_nonneg (tv μ x),norm_nonneg (tg μ x)]
  have transfer (f : ℝ→Gaia→ℂ) (w c : ℝ)
      (cont : ∀ μ,0<μ → μ≤1 → Continuous (f μ))
      (bound : ∀ μ,0<μ → μ≤1 → ∀ x∈boundsEarth, ‖f μ x‖≤A/(‖x‖+μ)^4)
      (ann : Tendsto (fun μ:ℝ=>w*(∫ x in orbShell μ,(f μ x).re)/Real.log μ⁻¹) (𝓝[>] 0) (𝓝 c)) :
      paid w f c :=
    lift_log (fun μ x=>(f μ x).re) w c A hA (fun μ p s=> Complex.continuous_re.comp (cont μ p s))
      (fun μ p s x hx=> (show ‖(f μ x).re‖≤‖f μ x‖ from Complex.abs_re_le_norm _).trans (bound μ p s x hx)) ann
  have zero_real (f : ℝ→Gaia→ℂ) (cont : ∀ μ,0<μ → μ≤1 → Continuous (f μ))
      (ann : Tendsto (fun μ:ℝ=>cartWeight*‖∫ x in orbShell μ,f μ x‖/Real.log μ⁻¹) (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun μ:ℝ=>cartWeight*(∫ x in orbShell μ,(f μ x).re)/Real.log μ⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have grow : Tendsto (fun μ:ℝ=>Real.log μ⁻¹) (𝓝[>] 0) atTop := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) _ ann
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0),
      (eventually_le_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,
      grow.eventually_gt_atTop 0] with μ hm small hl
    have hI : IntegrableOn (f μ) (orbShell μ) volume :=
      (astute (f μ) (cont μ hm small)).mono_set (fun _ hx=>shell_on hx)
    have re : (∫ x in orbShell μ,(f μ x).re)=(∫ x in orbShell μ,f μ x).re := integral_re hI
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hl,abs_mul,abs_of_pos cart_weight_pos,re]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) cart_weight_pos.le) hl.le
  have gLog := regulated_ghost_log_coefficient G simple b (R:=1) zero_lt_one le_rfl
  simp only [show orbShell 1=∅ by ext x; simp [orbShell],sdiff_empty,one_div] at gLog
  obtain ⟨_,_,_,_,vt,gt,weighted⟩ := bare_tadpole_shell_zero b hs fees bare simple
  exact ⟨transfer bv _ _ (fun μ h s=>(sv μ h s).2) (fun μ h s x hx=>(all μ h s x hx).2.1)
      (bare_vector_bubble_log hs fees bare simple b),
    transfer bg _ _ (fun μ h s=>(sg μ h s).2) (fun μ h s x hx=>(all μ h s x hx).2.2.2) gLog,
    transfer tv _ _ (fun μ h s=>(sv μ h s).1) (fun μ h s x hx=>(all μ h s x hx).1)
      (zero_real tv (fun μ h s=>(sv μ h s).1) vt),
    transfer tg _ _ (fun μ h s=>(sg μ h s).1) (fun μ h s x hx=>(all μ h s x hx).2.2.1)
      (zero_real tg (fun μ h s=>(sg μ h s).1) gt),
    transfer T _ _ st combined (zero_real T st weighted)⟩

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_bloch_cube

#print axioms OctoberRecovery.Stationary.bare_all_cell_jet_bounds
#print axioms OctoberRecovery.Stationary.bare_jet_continuity
