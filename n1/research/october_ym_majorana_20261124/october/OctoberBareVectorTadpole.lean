-- SPDX-License-Identifier: Apache-2.0
import OctoberBareVectorRegulator
import OctoberBareRegulatorTadpoleDerivative

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function Filter Set Metric YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson YM.Bloch
  YM.Laurent YM.Stationary YM.Stationary.Audience Matrix
open scoped Topology BigOperators ContDiff

private theorem archive_trace {α ι : Type} [Fintype α] [DecidableEq α] {σ : ℝ}
    {F : Film ι α α} (h : Play F σ) (hs : 0<σ) (a : ι) (z : GlideTrack) :
    AnalyticAt ℝ (fun q => trace (ashR F a q)) z :=
  (ContDiffAt.sum (s:=Finset.univ) (f:=fun i q=> ashR F a q i i) (n:=ω)
    (fun i _=> (archiveR h hs z a i i).contDiffAt)).analyticAt

/-- The fixed unregulated Wilson vector arch contributes at most a multiple of
    the inverse squared radius, including the regulated bare vacuum inverse. -/
theorem bare_vector_direct_annulus {G : Gauge} {H : Jar G} {σ A : ℝ}
    (hs : 0<σ) (fees : H.fees σ A) (bare : H.grey) :
    ∃ B : ℝ, 0≤B ∧ ∀ (b : Fslot G) (k : Track), FrontBox k → ∀ (μ : ℝ),
    0<μ → μ≤1 → μ≤flay k →
    ‖flareY 2 (fun t : ℝ =>
      let p := axes (t • step (0:Axis) : Track)
      trace (((massif G μ H.cast).tab (axes k))⁻¹*
        (granary G H.cast).arch b b (-p) p (axes k)))‖ ≤ B/(flay k)^2 := by
  let F := granary G H.cast
  let R (b : Fslot G) (z : GlideTrack) := trace (ashR F b z)
  have live : Play F σ := fees.live.plus (matina_green.pay matina_green.rear)
  have reg b z : AnalyticAt ℝ (R b) z := archive_trace live hs b z
  obtain ⟨B,pos,bound⟩ := balconyC (2*Real.pi) 2
    (fun (b : Fslot G) (z : GlideTrack) (_ _ : Unit) => R b z)
    (fun b _ _ z => reg b z)
  refine ⟨16*B,by positivity,?_⟩
  intro b k box μ hm hμ ann
  let a : GlideTrack := (0,k)
  let d : GlideTrack := (step (0:Axis),0)
  let V (t : ℝ) := R b (a+t • d)
  have analytic : AnalyticAt ℝ V 0 := by
    have input : AnalyticAt ℝ (R b) (a+(0:ℝ) • d) := by simpa only [zero_smul,add_zero] using reg b a
    have tang : ContDiffAt ℝ ω (fun t : ℝ => a+t • d) 0 := by fun_prop
    exact (input.contDiffAt.comp 0 tang).analyticAt
  have ha : a∈closedBall 0 (2*Real.pi) := by
    simpa [a,mem_closedBall,dist_zero_right] using ((orbit_at k).trans (orbit_boundary k box))
  have hd : ‖d‖≤1 := by simpa [d] using singleStep 0
  have upper : ‖flareY 2 V‖≤B := by
    rw [show flareY 2 V=_ from sipRay (u:=2) a d (reg b a)]
    refine (ContinuousMultilinearMap.le_opNorm ..).trans ?_
    have factor : ∏ _ : Fin 2, ‖d‖ ≤ 1 := by simpa using pow_le_one₀ (norm_nonneg _) hd (n:=2)
    exact (mul_le_of_le_one_right (norm_nonneg _) factor).trans (bound 2 le_rfl b () () a ha)
  have realK := axes_real k
  obtain ⟨tab,_⟩ := bare_final_symbols hs fees bare hm hμ
    (YM.Work.F07.realStrip _ (lt_min hs (by positivity)) realK)
  have nt : throne μ (axes k)≠0 := norm_pos_iff.mp
    ((mul_pos (by norm_num) (peb_pos _ hm)).trans_le (throne_pays realK hm))
  let s := (shadeK (axes k))^2
  let r := flay k
  let T := s+μ^20*(s+μ^2)⁻¹^9
  have hr : 0<r := hm.trans_le ann
  have rad : r^2/16≤s := (shadeK_rectangle k box).1
  have sp : 0<s := (by positivity : 0<r^2/16).trans_le rad
  have tp : 0<T := by dsimp [T]; positivity
  have T0 : throne μ (axes k)=(T:ℂ) := by
    unfold throne satin damp soda
    rw [stone_real realK]
    dsimp only [s,T]
    push_cast
    ring
  have inv : ‖(throne μ (axes k))⁻¹‖≤16/r^2 := by
    rw [T0,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp,
      inv_le_comm₀ tp (by positivity),inv_div]
    dsimp only [T]
    linarith [show 0≤μ^20*(s+μ^2)⁻¹^9 by positivity]
  have reduce (t : ℝ) :
      trace (((massif G μ H.cast).tab (axes k))⁻¹*(granary G H.cast).arch b b
        (-axes (t • step (0:Axis) : Track)) (axes (t • step (0:Axis) : Track)) (axes k)) =
      (throne μ (axes k))⁻¹*V t := by
    rw [tab,inverse_stamp _ nt,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]
    simp [V,a,d,R,ashR,F]
  simp_rw [reduce]
  rw [flare_scale analytic,norm_mul]
  exact (mul_le_mul inv upper (norm_nonneg _) (by positivity)).trans_eq (by change _=16*B/r^2; ring)

private theorem four_scalar_jets (gv g : ℝ→ℂ) (C : ℂ) (hv : AnalyticAt ℝ gv 0)
    (hg : AnalyticAt ℝ g 0) : flareY 2 (fun t=> gv t+4*(g t-C)) =
      flareY 2 gv+4*flareY 2 g := by
  let d (t : ℝ) := g t-C
  have hc : AnalyticAt ℝ (fun _ : ℝ=>C) 0 := analyticAt_const
  have hd : AnalyticAt ℝ d 0 := hg.sub hc
  have h4 : AnalyticAt ℝ (fun t : ℝ => (4:ℂ)*d t) 0 :=
    (show AnalyticAt ℝ (fun _ : ℝ => (4:ℂ)) 0 from analyticAt_const).mul hd
  have one : flareY 2 (fun t => gv t+4*(g t-C)) =
      flareY 2 gv + flareY 2 (fun t=> (4:ℂ)*d t) := flare_add hv h4
  have two : flareY 2 (fun t=> (4:ℂ)*d t)=4*flareY 2 d := flare_scale hd 4
  have three : flareY 2 d = flareY 2 g-flareY 2 (fun _ : ℝ => C) := flare_dec hg hc
  have four : flareY 2 (fun _ : ℝ => C)=0 := flare_oneZ C (by decide)
  rw [one,two,three,four,sub_zero]

set_option maxHeartbeats 500000 in
/-- The full vector tadpole separates into its fixed Wilson two-leg term and
    four scalar regulator traces. -/
theorem bare_vector_tadpole_annulus {G : Gauge} {H : Jar G} {σ A : ℝ}
    (hs : 0<σ) (fees : H.fees σ A) (bare : H.grey) (simple : G.Simple) :
    ∃ B : ℝ, 0≤B ∧ ∀ {ι : Type} (S : Burst ι (Fslot G)) (b : G.ColorIndex)
    (i : ι) (μ : ℝ), 0<μ → μ≤1 → FrontBox (S.lens i) → μ≤flay (S.lens i) →
    S.boost i=step 0 → S.mark i=(coord 1,b) →
    ‖flareY 2 (fun t => (upperJet S (fun _ => massif G μ H.cast) i t).trace)‖ ≤
      B/(flay (S.lens i))^2 +
      4*|G.casimir| *(31680*16^14+2640*16^13)*μ^20/(flay (S.lens i))^24 ∧
    ‖(1/4:ℂ)*flareY 2 (fun t => (upperJet S (fun _ => massif G μ H.cast) i t).trace) -
      (1/2:ℂ)*flareY 2 (fun t => (upperJet S (fun _ => coring G μ) i t).trace)‖ ≤
      B/(4*(flay (S.lens i))^2) +
      |G.casimir| *(31680*16^14+2640*16^13)*μ^20/(2*(flay (S.lens i))^24) := by
  obtain ⟨B,pos,bound⟩ := bare_vector_direct_annulus hs fees bare
  refine ⟨B,pos,?_⟩
  intro ι S b i μ hm hμ box ann boost mark
  let a : Fslot G := (coord 1,b)
  let k := axes (S.lens i)
  let p (t : ℝ) := axes (t • step (0:Axis) : Track)
  let V := ((massif G μ H.cast).tab k)⁻¹
  let Q := ((coring G μ).tab k)⁻¹
  let gv (t : ℝ) := trace (V*(granary G H.cast).arch a a (-(p t)) (p t) k)
  let g (t : ℝ) := trace (upperJet S (fun _ => coring G μ) i t)
  let C := trace (Q*(quarry G).arch a a 0 0 k)
  have realK : star k=k := axes_real _
  have gs (t : ℝ) : g t = C+trace (Q*(chisel G μ).arch a a (-(p t)) (p t) k) := by
    simp only [g,upperJet,carre,storm,springM,oozeY,boost,mark]
    change trace (Q*((quarry G).arch a a (-(p t)) (p t) k+
      (chisel G μ).arch a a (-(p t)) (p t) k))=_
    rw [Matrix.mul_add,Matrix.trace_add,quarry_arch_opposite]
  have value t : trace (upperJet S (fun _=>massif G μ H.cast) i t) =
      gv t+4*(g t-C) := by
    simp only [upperJet,carre,storm,springM,oozeY,boost,mark]
    change trace (V*((granary G H.cast).arch a a (-(p t)) (p t) k+
      (graniteF G μ).arch a a (-(p t)) (p t) k))=_
    have four := four_regulator_tadpoles hs fees bare hm hμ a a (-(p t)) (p t) k realK
    change trace (V*(graniteF G μ).arch a a (-(p t)) (p t) k) =
      4*trace (Q*(chisel G μ).arch a a (-(p t)) (p t) k) at four
    rw [Matrix.mul_add,Matrix.trace_add,four,gs]
    dsimp only [gv]
    ring
  have analytic {α : Type} [Fintype α] [DecidableEq α] {F : Film (Fslot G) α α}
      {τ : ℝ} (live : Play F τ) (pt : 0<τ) (M : CompM α α) :
      AnalyticAt ℝ (fun t : ℝ=>trace (M*F.arch a a (-(p t)) (p t) k)) 0 := by
    let line (t : ℝ) : GlideTrack := (t • step (0:Axis),S.lens i)
    have tang : ContDiffAt ℝ ω line 0 := by dsimp only [line]; fun_prop
    apply Prick.sides
    intro u v
    simp only [Matrix.mul_apply]
    refine Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul ?_)
    exact ((archiveR live pt (line 0) a j v).contDiffAt.comp 0 tang).analyticAt
  have hv : AnalyticAt ℝ gv 0 :=
    analytic (fees.live.plus (matina_green.pay matina_green.rear)) hs V
  have hg : AnalyticAt ℝ g 0 := by
    change AnalyticAt ℝ (fun t => trace (upperJet S (fun _=>coring G μ) i t)) 0
    simp only [upperJet,carre,storm,oozeY,springM,boost,mark]
    exact analytic (flake hm hμ) (by positivity) Q
  have hval : flareY 2 (fun t=>trace (upperJet S (fun _=>massif G μ H.cast) i t)) =
      flareY 2 gv+4*flareY 2 g := by
    exact (congrArg (flareY 2) (funext value)).trans (four_scalar_jets gv g C hv hg)
  have vcap : ‖flareY 2 gv‖≤B/(flay (S.lens i))^2 := bound a _ box μ hm hμ ann
  have gcap : ‖flareY 2 g‖≤_ := bare_tadpole_annulus G simple S b i μ hm hμ box ann boost mark
  rw [hval]
  constructor
  · apply (norm_add_le _ _).trans
    rw [norm_mul,show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
    calc
      _ ≤ B/(flay (S.lens i))^2 +
        4*(|G.casimir| *(31680*16^14+2640*16^13)*μ^20/(flay (S.lens i))^24) := by gcongr
      _ = _ := by ring
  · change ‖(1/4:ℂ)*(flareY 2 gv+4*flareY 2 g)-(1/2:ℂ)*flareY 2 g‖≤_
    rw [show (1/4:ℂ)*(flareY 2 gv+4*flareY 2 g)-(1/2:ℂ)*flareY 2 g =
      (1/4:ℂ)*flareY 2 gv+(1/2:ℂ)*flareY 2 g by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,show ‖(1/4:ℂ)‖=(1/4:ℝ) by norm_num,
      show ‖(1/2:ℂ)‖=(1/2:ℝ) by norm_num]
    calc
      _ ≤ (1/4:ℝ)*(B/(flay (S.lens i))^2) + (1/2:ℝ)*
        (|G.casimir| *(31680*16^14+2640*16^13)*μ^20/(flay (S.lens i))^24) := by gcongr
      _ = _ := by ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_vector_direct_annulus
#print axioms OctoberRecovery.Stationary.bare_vector_tadpole_annulus
