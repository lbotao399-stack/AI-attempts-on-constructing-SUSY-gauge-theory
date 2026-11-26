-- SPDX-License-Identifier: Apache-2.0
import OctoberBareBlochCube

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function Filter Set YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson YM.Bloch YM.Laurent
  YM.Stationary YM.Stationary.Audience Matrix
open scoped Topology BigOperators ContDiff

private theorem throne_origin (μ : ℝ) (mass : 0<μ) : throne μ 0=(μ:ℂ)^2 := by
  have stone0 : stone (0:Momentum)=0 := by simp [stone,Exterior.q,dotProduct]
  have nz : (μ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr mass.ne'
  unfold throne satin damp soda
  rw [stone0]
  field_simp
  ring

private theorem regulator_vertex_zero {G : Gauge} {μ : ℝ} (mass : 0<μ)
    (b : G.ColorIndex) (k : Track) (orth : k 1=0) (t : ℝ) :
    (graniteF G μ).spot (coord 1,b) (axes (t • step 0)) (axes k)=0 := by
  let p := axes (t • step (0:Axis) : Track)
  let a : Fslot G := (coord 1,b)
  have zeroQ (u v : G.ColorIndex) :
      (quarry G).spot a p (axes k) (vac,u) (vac,v)=0 := by
    rw [quarry_transverse_sine,orth]
    simp
  have zeroC (u v : G.ColorIndex) :
      (coring G μ).spot a p (axes k) (vac,u) (vac,v)=0 := by
    rw [coring_transverse_sine mass,orth]
    simp
  ext ⟨i,u⟩ ⟨j,v⟩
  obtain ⟨i,rfl⟩ := axisEquiv.surjective i
  obtain ⟨j,rfl⟩ := axisEquiv.surjective j
  have eqn := (granite_axis_diagonal G μ i j u v a a p p (axes k)).2.1
  have ch : (chisel G μ).spot a p (axes k) (vac,u) (vac,v)=0 := by
    have h := zeroC u v
    change (quarry G).spot a p (axes k) (vac,u) (vac,v)+_=0 at h
    simpa only [zeroQ,zero_add] using h
  rw [ch,ite_self] at eqn
  exact eqn

private theorem bare_first_jet {G : Gauge} {H : Jar G} {σ M : ℝ}
    (hs : 0<σ) (fees : H.fees σ M) (bare : H.grey) (b : G.ColorIndex) (p k : Track) :
    let F (t : ℝ) := (granary G H.cast).spot (coord 1,b) (axes (t • p)) (axes (t • k))
    Prick F ∧ F 0=0 ∧ jarY 1 F=herr (coord 1,b) p k := by
  intro F
  let a : Fslot G := (coord 1,b)
  have live : Play (granary G H.cast) σ := fees.live.plus (matina_green.pay matina_green.rear)
  have smooth : Prick F := by
    intro i j
    let L (t : ℝ) : GlideTrack := (t • p,t • k)
    have path : AnalyticAt ℝ L 0 := by unfold L; fun_prop
    exact ((live.spot a).windowR hs (L 0) i j).comp path
  have z : F 0=0 := by
    ext1 i j
    have analytic := ((live.spot a).windowR hs 0 i j).sub ((herr_cont a i j).contDiffAt.analyticAt)
    have value := (rays_at_zero analytic).mp ((howlin bare fees hs a i j).weaker (by decide : 1≤2))
    simpa [F,a,herr,vectorC,ghostC,tachy] using value
  refine ⟨smooth,z,?_⟩
  ext ⟨i,u⟩ ⟨j,v⟩
  obtain ⟨i,rfl⟩ := axisEquiv.surjective i
  obtain ⟨j,rfl⟩ := axisEquiv.surjective j
  change flareY 1 (fun t=>F t (coord i,u) (coord j,v))=herr (coord 1,b) p k (coord i,u) (coord j,v)
  rw [flare1,herr_pitch]
  apply HasDerivAt.deriv
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [zero_add,z,Matrix.zero_apply,sub_zero,Complex.real_smul,Complex.ofReal_inv] using
    vectorPing bare fees hs i j 1 u v b p k

theorem bare_ghost_origin_jets {G : Gauge} (simple : G.Simple) (b : G.ColorIndex)
    {μ : ℝ} (mass : 0<μ) (small : μ≤1) :
    regulatedGhostJet b μ 0=0 ∧
    flareY 2 (fun t=>(upperJet (transverseGhost b) (fun _=>coring G μ) (0:Gaia) t).trace)=0 := by
  constructor
  · have zeroTrace (t : ℝ) :
        (lowerJet (transverseGhost b) (fun _=>coring G μ) (0:Gaia) t).trace=0 := by
      rw [bare_ghost_bubble (transverseGhost b) b (0:Gaia) t μ mass small simple rfl rfl]
      simp [transverseGhost]
    unfold regulatedGhostJet
    simp_rw [zeroTrace]
    exact flare_oneZ _ (by decide)
  · rw [bare_tadpole_second G simple (transverseGhost b) b (0:Gaia) μ mass small rfl rfl]
    simp [transverseGhost]


/-- The weighted spin term at the isolated zero cell comes entirely from the two
    first-order vertices; the regulated vacuum inverses are both μ⁻². -/
theorem bare_vector_origin_bubble {G : Gauge} {H : Jar G} {σ M : ℝ} (hs : 0<σ)
    (fees : H.fees σ M) (bare : H.grey) (simple : G.Simple) (b : G.ColorIndex)
    {μ : ℝ} (mass : 0<μ) (small : μ≤1) :
    flareY 2 (fun t=>(lowerJet (transverseGhost b) (fun _=>massif G μ H.cast) (0:Gaia) t).trace)
      =16*(G.casimir:ℂ)/(μ:ℂ)^4 := by
  let a : Fslot G := (coord 1,b)
  let e : Track := step 0
  let F := granary G H.cast
  let V := massif G μ H.cast
  let p (t : ℝ) := axes (t • e)
  let A (t : ℝ) := F.spot a (axes (t • (-e))) (axes (t • e))
  let B (t : ℝ) := F.spot a (axes (t • e)) (axes (t • (0:Track)))
  obtain ⟨ha,za,da⟩ := bare_first_jet hs fees bare b (-e) e
  obtain ⟨hb,zb,db⟩ := bare_first_jet hs fees bare b e 0
  change Prick A at ha
  change Prick B at hb
  change A 0=0 at za
  change B 0=0 at zb
  let U (t : ℝ) := (A t*B t).trace
  have hU : AnalyticAt ℝ U 0 := (ha.mult hb).sides
  have zU : U 0=0 := by simp [U,za]
  have dU : flareY 1 U=0 := by
    rw [show flareY 1 U=_ from flare_trc (n:=1) (ha.mult hb),jar_ini ha hb,za,zb]
    simp
  have spin : trace (herr a (-e) e * herr a e 0)=(8:ℂ)*G.casimir := by
    have two (s : ℝ) (k : Track) : herr a (s • e) k=flail ((perL k) • 1 + plaid s) (tintX b) :=
      braidVec b k s
    have minus : (-1:ℝ) • e = -e := neg_one_smul ℝ e
    have vminus := two (-1) e
    have vplus := two 1 0
    rw [minus] at vminus
    rw [one_smul] at vplus
    rw [vminus,vplus,flailTrace]
    have p0 : perL (0:Track)=0 := by simp [perL,tachy]
    have p1 : perL e=0 := by simp [perL,tachy,e,step]
    simp only [p1,p0,zero_smul,zero_add]
    have tr := plaidSurge 1 (0:ℂ)
    simp at tr
    rw [tr,tintTrace b simple]
    ring
  have ddU : flareY 2 U=16*(G.casimir:ℂ) := by
    rw [show flareY 2 U=_ from flare_trc (n:=2) (ha.mult hb),jar_multi ha hb,za,zb]
    change jarY 1 A=herr a (-e) e at da
    change jarY 1 B=herr a e 0 at db
    rw [da,db]
    simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.trace_add,spin]
    ring
  let τ := min σ (μ*(1/128:ℝ))
  have ht : 0<τ := lt_min hs (by positivity)
  have live : Play V τ := massif_green mass small (min_le_right ..) (fees.live.mono (min_le_left ..))
  have tab (k : Track) : V.tab (axes k) = throne μ (axes k) • 1 :=
    (bare_final_symbols hs fees bare mass small (YM.Work.F07.realStrip _ ht (axes_real k))).1
  have nz (k : Track) : throne μ (axes k) ≠ 0 := norm_pos_iff.mp
    ((mul_pos (by norm_num) (peb_pos _ mass)).trans_le (throne_pays (axes_real _) mass))
  have inv (k : Track) : (V.tab (axes k))⁻¹=(throne μ (axes k))⁻¹ • 1 := by
    rw [tab,inverse_stamp _ (nz k)]
  let D (t : ℝ) := (throne μ (axes (0:Track)))⁻¹*(throne μ (p t))⁻¹
  have hD : AnalyticAt ℝ D 0 := by
    have eqn (k : Track) : V.tab (axes k) a a = throne μ (axes k) := by rw [tab]; simp
    have w (k : Track) : AnalyticAt ℝ (fun x=>throne μ (axes x)) k := by
      simpa only [eqn] using live.tab.craft ht k a a
    have path : AnalyticAt ℝ (fun t : ℝ=> t • e) 0 := by fun_prop
    exact analyticAt_const.mul (((w _).comp path).inv (nz _))
  have point (t : ℝ) :
      (lowerJet (transverseGhost b) (fun _=>V) (0:Gaia) t).trace = D t*U t := by
    have pneg : -p t=axes (t • (-e)) := by dsimp [p]; rw [smul_neg,axes_flip]
    have pneg' : axes ((-t) • e) = axes (t • (-e)) := by rw [neg_smul,smul_neg]
    have reg0 := regulator_vertex_zero (G:=G) mass b (0:Track) rfl t
    have reg1 := regulator_vertex_zero (G:=G) mass b (t • e) (by simp [e,step]) (-t)
    have spot0 : V.spot a (p t) (axes (0:Track))=B t := by
      change F.spot a (p t) (axes (0:Track))+(graniteF G μ).spot a (p t) (axes (0:Track))=_
      rw [reg0,add_zero]
      simp [B,p,smul_zero]
    have spot1 : V.spot a (-p t) (p t)=A t := by
      change F.spot a (-p t) (p t)+(graniteF G μ).spot a (-p t) (p t)=_
      change (graniteF G μ).spot a (axes ((-t) • e)) (p t)=0 at reg1
      rw [pneg',← pneg] at reg1
      rw [reg1,add_zero,pneg]
    change trace ((V.tab (axes (exileE (0:Gaia))))⁻¹ *
      V.spot a (-p t) (axes (exileE (0:Gaia))+p t) *
      (V.tab (axes (exileE (0:Gaia))+p t))⁻¹ * V.spot a (p t) (axes (exileE (0:Gaia))))=_
    change trace ((V.tab (axes (0:Track)))⁻¹ *
      V.spot a (-p t) (axes (0:Track)+p t) * (V.tab (axes (0:Track)+p t))⁻¹ *
      V.spot a (p t) (axes (0:Track)))=_
    have zero : axes (0:Track)=0 := by ext; simp [axes]
    have inv0 := inv (0:Track)
    rw [zero] at inv0
    have invp := inv (t • e)
    change (V.tab (p t))⁻¹=(throne μ (p t))⁻¹ • 1 at invp
    simp only [zero,zero_add] at spot0 ⊢
    rw [spot1,spot0,inv0,invp]
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,
      smul_smul,Matrix.trace_smul,smul_eq_mul,D,U,p,zero]
    ring
  change flareY 2 (fun t=>(lowerJet (transverseGhost b) (fun _=>V) (0:Gaia) t).trace)=_
  simp_rw [point]
  change flareY 2 (D*U)=_
  rw [flare_second hD hU,dU,zU,ddU]
  simp only [mul_zero,add_zero]
  have zero : axes (0:Track)=0 := by ext; simp [axes]
  simp only [D,p,zero_smul,zero,throne_origin μ mass]
  field_simp


private theorem affine_second {R : ℝ→ℂ} (K c : ℂ) (reg : AnalyticAt ℝ R 0) :
    flareY 2 (fun t=>K*R t+c)=K*flareY 2 R := by
  have split := flare_add (n:=2) (x:=fun t:ℝ=>K*R t) (y:=fun _:ℝ=>c)
    ((analyticAt_const (v:=K)).mul reg) (analyticAt_const (v:=c))
  exact split.trans ((congrArg₂ (·+·) (flare_scale (n:=2) reg K)
    (flare_oneZ c (by decide : 0<2))).trans (add_zero _))

set_option maxRecDepth 3500 in
set_option maxHeartbeats 800000 in
/-- The vector two-leg zero cell contains only the direct unregulated vertex,
    multiplied by the zero-momentum propagator. -/
theorem bare_vector_origin_tadpole {G : Gauge} {H : Jar G} {σ M : ℝ} (hs : 0<σ)
    (fees : H.fees σ M) (bare : H.grey) (simple : G.Simple) (b : G.ColorIndex)
    {μ : ℝ} (mass : 0<μ) (small : μ≤1) :
    let a : Fslot G := (coord 1,b)
    let p (t : ℝ) := axes (t • step (0:Axis) : Track)
    flareY 2 (fun t=>(upperJet (transverseGhost b) (fun _=>massif G μ H.cast) (0:Gaia) t).trace) =
      ((μ:ℂ)^2)⁻¹ * flareY 2 (fun t=>((granary G H.cast).arch a a (-p t) (p t) 0).trace) := by
  intro a p
  let F := granary G H.cast
  let V := massif G μ H.cast
  let R (t : ℝ) := (F.arch a a (-p t) (p t) 0).trace
  let K := ((μ:ℂ)^2)⁻¹
  let fixed := 4*K*(-9*(μ:ℂ)^20*((soda μ 0)⁻¹)^10)*((quarry G).arch a a 0 0 0).trace
  have live : Play F σ := fees.live.plus (matina_green.pay matina_green.rear)
  have z : axes (0:Track)=0 := by ext; simp [axes]
  have reg : AnalyticAt ℝ R 0 := by
    let l (t : ℝ) : GlideTrack := (t • step (0:Axis),0)
    have hs' : AnalyticAt ℝ l 0 := by dsimp [l]; fun_prop
    have ht := (ContDiffAt.sum (s:=Finset.univ) (f:=fun i v=> ashR F a v i i) (n:=ω)
      (fun i _ => (archiveR live hs (l 0) a i i).contDiffAt)).analyticAt.comp hs'
    simpa only [l,Function.comp_def,ashR,z,p,R,Matrix.trace,Matrix.diag_apply] using ht
  have vInv : (V.tab 0)⁻¹=K • 1 := by
    have tab := (bare_final_symbols hs fees bare mass small (YM.Work.F07.realStrip _
      (lt_min hs (by positivity)) (by simp : star (0:Momentum)=0))).1
    rw [tab,throne_origin μ mass,inverse_stamp _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr mass.ne'))]
  have gInv : ((coring G μ).tab 0)⁻¹=K • 1 := by
    have tab := (bare_final_symbols hs fees bare mass small (YM.Work.F07.realStrip _
      (lt_min hs (by positivity)) (by simp : star (0:Momentum)=0))).2
    rw [tab,throne_origin μ mass,inverse_stamp _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr mass.ne'))]
  have val (t : ℝ) :
      (upperJet (transverseGhost b) (fun _=>V) (0:Gaia) t).trace = K*R t+fixed := by
    have direct := chisel_tadpole_trace G simple b (p t) 0 μ mass (axes_real _) (by simp) (by simp [p,axes,step])
    have four := four_regulator_tadpoles hs fees bare mass small a a (-p t) (p t) 0 (by simp)
    rw [gInv,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul] at four
    have directV : trace ((V.tab 0)⁻¹ * F.arch a a (-p t) (p t) 0) = K*R t := by
      rw [vInv,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]
    have regulator : trace ((V.tab 0)⁻¹ * (graniteF G μ).arch a a (-p t) (p t) 0) = fixed := by
      apply four.trans
      change 4*(K*((chisel G μ).arch (coord 1,b) (coord 1,b) (-p t) (p t) 0).trace)=_
      rw [direct]
      simp only [Pi.zero_apply,Complex.sin_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero]
      dsimp only [fixed,a]
      ring
    have base : (upperJet (transverseGhost b) (fun _=>V) (0:Gaia) t).trace =
        trace ((V.tab 0)⁻¹ * F.arch a a (-p t) (p t) 0) +
        trace ((V.tab 0)⁻¹ * (graniteF G μ).arch a a (-p t) (p t) 0) := by
      simp only [upperJet,carre,storm,springM,oozeY,transverseGhost]
      change trace ((V.tab (axes (0:Track)))⁻¹ * V.arch a a (-(p t)) (p t) (axes (0:Track)))=_
      rw [z]
      have expand : V.arch a a (-p t) (p t) 0 = F.arch a a (-p t) (p t) 0 +
          (graniteF G μ).arch a a (-p t) (p t) 0 := rfl
      exact (congrArg (fun W=>trace ((V.tab 0)⁻¹ * W)) expand).trans (by rw [Matrix.mul_add,Matrix.trace_add])
    exact base.trans (congrArg₂ (·+·) directV regulator)
  change flareY 2 (fun t=>(upperJet (transverseGhost b) (fun _=>V) (0:Gaia) t).trace)=K*flareY 2 R
  exact (congrArg (flareY 2) (funext val)).trans (affine_second K fixed reg)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_ghost_origin_jets
#print axioms OctoberRecovery.Stationary.bare_vector_origin_bubble
#print axioms OctoberRecovery.Stationary.bare_vector_origin_tadpole
