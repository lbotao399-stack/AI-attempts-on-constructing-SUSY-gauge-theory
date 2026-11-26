-- SPDX-License-Identifier: Apache-2.0
import OctoberBareTadpoleShell
import OctoberGhostContinuum
import OctoberContinuousRegulator

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function Filter Set MeasureTheory YM YM.Lattice YM.RG YM.Precision YM.Wilson YM.Exterior
  YM.Bloch YM.Laurent YM.Stationary YM.Stationary.Audience Matrix
open YM.WilsonStartup.Design YM.Push.Uniform
open scoped Topology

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

private theorem bare_four_channels {G : Gauge} {H : Jar G} {σ M : ℝ}
    (hs : 0<σ) (fees : H.fees σ M) (bare : H.grey) (b : G.ColorIndex) (μ : ℝ)
    (p : Orion H σ 1 1 0) (pm : p.μ=μ) (pb : p.a=b) (ph : (p.l.combine H).cast=H.cast)
    (x : Gaia) (box : FrontBox (exileE x)) :
    let S := transverseGhost b
    let V := massif G μ H.cast
    let Q := coring G μ
    let T := (1/4:ℂ)*flareY 2 (fun t => (upperJet S (fun _=>V) x t).trace) -
      (1/2:ℂ)*flareY 2 (fun t=> (upperJet S (fun _=>Q) x t).trace)
    keelRay (amena μ G H.cast) b (exileE x)=
      T+(1/2:ℂ)*regulatedGhostJet b μ x-(1/4:ℂ)*flareY 2 (fun t=>(lowerJet S (fun _=>V) x t).trace) := by
  intro S V Q T
  let f (_ : Unit) : Hstar H σ 1 1 0 := ⟨exileE x,p,box⟩
  let X := Looming f
  let K := BundleS f
  have live := getReals (Bundled f) bare fees hs (Looms f) zero_lt_one
    (fun i=> (f i).p.a) (fun _=>rfl) (fun _=>rfl)
  have coin := live.coin ()
  let fv (i : Unit) := massif G (K.μ i) (K.useJar H i)
  let fq (i : Unit) := coring G (K.μ i)
  have vec : flareY 2 (rod X fv ()) = flareY 2 (fun t=>(upperJet X fv () t).trace)-
      flareY 2 (fun t=>(lowerJet X fv () t).trace) := rod_plucked live.first ()
  have gh : flareY 2 (rod X fq ()) = flareY 2 (fun t=>(upperJet X fq () t).trace)-
      flareY 2 (fun t=>(lowerJet X fq () t).trace) := rod_plucked live.spare ()
  change keelRay (amena p.μ G (p.l.combine H).cast) p.a (exileE x) =
    (1/2:ℂ)*((1/2:ℂ)*flareY 2 (rod X fv ())-flareY 2 (rod X fq ())) at coin
  rw [vec,gh] at coin
  change keelRay (amena p.μ G (p.l.combine H).cast) p.a (exileE x) =
    (1/2:ℂ)*((1/2:ℂ)*(flareY 2 (fun t=>(upperJet X (fun _=>massif G p.μ (p.l.combine H).cast) () t).trace)-
      flareY 2 (fun t=>(lowerJet X (fun _=>massif G p.μ (p.l.combine H).cast) () t).trace))-
      (flareY 2 (fun t=>(upperJet X (fun _=>coring G p.μ) () t).trace)-
       flareY 2 (fun t=>(lowerJet X (fun _=>coring G p.μ) () t).trace))) at coin
  dsimp only [X,Looming,f] at coin
  rw [pm,ph,pb] at coin
  simp only [T,regulatedGhostJet,upperJet,lowerJet,carre,coup,oozeY,storm,springM,boltB,boltA,boomY,heatXp,
    S,transverseGhost,V,Q] at coin ⊢
  linear_combination coin

/-- The standalone regulated Wilson vector bubble in the submitted unit annulus,
    with the original determinant weight and transverse Taylor coefficient. -/
theorem bare_vector_bubble_log {G : Gauge} {H : Jar G} {σ M : ℝ}
    (hs : 0<σ) (fees : H.fees σ M) (bare : H.grey) (simple : G.Simple) (b : G.ColorIndex) :
    let V (μ : ℝ) (x : Gaia) := flareY 2 (fun t =>
      (lowerJet (transverseGhost b) (fun _=>massif G μ H.cast) x t).trace)
    Tendsto (fun μ : ℝ =>
      (-(cartWeight/4)*(∫ x in orbShell μ,(V μ x).re))/Real.log μ⁻¹)
      (𝓝[>] 0) (𝓝 (-10*G.casimir/(24*Real.pi^2))) := by
  intro V
  let S := transverseGhost b
  let T (μ : ℝ) (x : Gaia) := (1/4:ℂ)*flareY 2 (fun t => (upperJet S (fun _=>massif G μ H.cast) x t).trace)-
    (1/2:ℂ)*flareY 2 (fun t=> (upperJet S (fun _=>coring G μ) x t).trace)
  let D (μ : ℝ) (x : Gaia) := keelRay (amena μ G H.cast) b (exileE x)
  let L (μ : ℝ) := Real.log μ⁻¹
  have growth : Tendsto L (𝓝[>] 0) atTop := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have empty : orbShell 1=∅ := by ext x; simp [orbShell]
  obtain ⟨B,hB,whole⟩ := wilson_shell_error simple fees bare zero_lt_one hs 1 0
  obtain ⟨_,_,paid,_,_,_,tlog⟩ := bare_tadpole_shell_zero b hs fees bare simple
  have gLog := regulated_ghost_log_coefficient G simple b (R:=1) zero_lt_one le_rfl
  simp only [empty,sdiff_empty,one_div] at gLog
  obtain ⟨C,_,gPaid⟩ := regulated_ghost_continuum_shell G simple
  have theorem_data (μ : ℝ) (hm : 0<μ) (small : μ≤1) :
      IntegrableOn (T μ) (orbShell μ) volume ∧
      |cartWeight*(∫ x in orbShell μ,(D μ x).re)+G.slopeConstant*L μ| ≤
        cartWeight*B*(3*Real.pi^2) ∧
      -(cartWeight/4)*(∫ x in orbShell μ,(V μ x).re)=
        cartWeight*(∫ x in orbShell μ,(D μ x).re)-
        cartWeight*(∫ x in orbShell μ,(T μ x).re)-
        cartWeight/2*(∫ x in orbShell μ,(regulatedGhostJet b μ x).re) := by
    obtain ⟨p,pm,pb,ph⟩ := bare_trial hs fees bare μ hm small b
    have price := whole p μ 1 pm.le small le_rfl
    simp only [pm,pb,ph,empty,sdiff_empty,one_div] at price
    obtain ⟨J,_,_,_,strip⟩ := p.rate.done
    rw [pm,ph] at strip
    have full : IntegrableOn (fun x=>(D μ x).re) boundsEarth volume := (astute _ (keel_hold b strip)).re
    have dP : IntegrableOn (fun x=>(D μ x).re) (orbShell μ) volume := full.mono_set (fun _ h => shell_on h)
    have gP := (gPaid b hm le_rfl small le_rfl).1
    rw [empty,sdiff_empty] at gP
    have tP : IntegrableOn (T μ) (orbShell μ) volume :=
      ((paid μ hm small).1.const_mul (1/4:ℂ)).sub ((paid μ hm small).2.const_mul (1/2:ℂ))
    refine ⟨tP,price.trans ?_,?_⟩
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg cart_weight_pos.le hB)
      calc
        _ = Real.pi^2*(2*(1-μ)+(1-μ^2)) := by field_simp [hm.ne']
        _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg Real.pi) hm.le,
          mul_nonneg (sq_nonneg Real.pi) (sq_nonneg μ)]
    · have val (x : Gaia) (hx : x∈orbShell μ) :
          (-1/4:ℝ)*(V μ x).re=(D μ x).re-(T μ x).re-(1/2:ℝ)*(regulatedGhostJet b μ x).re := by
        have vals := bare_four_channels hs fees bare b μ p pm pb ph x (cradleFront _ (shell_on hx))
        change D μ x = T μ x+(1/2:ℂ)*regulatedGhostJet b μ x-(1/4:ℂ)*V μ x at vals
        have re := congrArg Complex.re vals
        simp only [Complex.sub_re,Complex.add_re,Complex.mul_re] at re
        norm_num at re
        linarith
      have ints := setIntegral_congr_fun (μ:=volume) (f:=fun x=> (-1/4:ℝ)*(V μ x).re)
        (g:=fun x=>(D μ x).re-(T μ x).re-(1/2:ℝ)*(regulatedGhostJet b μ x).re) shell_meas val
      have tr : IntegrableOn (fun x => (T μ x).re) (orbShell μ) volume := tP.re
      have gr : IntegrableOn (fun x => (regulatedGhostJet b μ x).re) (orbShell μ) volume := gP.re
      rw [integral_const_mul,
        integral_sub (f:=fun x=>(D μ x).re-(T μ x).re)
          (g:=fun x=>(1/2:ℝ)*(regulatedGhostJet b μ x).re) (dP.sub tr) (gr.const_mul (1/2:ℝ)),
        integral_sub dP tr,integral_const_mul] at ints
      linear_combination cartWeight*ints
  have good : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0<μ ∧ μ≤1 := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0),
      (eventually_le_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with μ p h
    exact ⟨p,h⟩
  have dt : Tendsto (fun μ => cartWeight*(∫ x in orbShell μ,(D μ x).re)/L μ)
      (𝓝[>] 0) (𝓝 (-G.slopeConstant)) := by
    apply (tendsto_const_nhds (x:=-G.slopeConstant)).congr_dist
    apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) _ (growth.const_div_atTop (cartWeight*B*(3*Real.pi^2)))
    filter_upwards [good,growth.eventually_gt_atTop 0] with μ h hl
    rw [Real.dist_eq,abs_sub_comm,sub_neg_eq_add,div_add' _ _ _ hl.ne',abs_div,abs_of_pos hl]
    exact div_le_div_of_nonneg_right (theorem_data μ h.1 h.2).2.1 hl.le
  have tt : Tendsto (fun μ => cartWeight*(∫ x in orbShell μ,(T μ x).re)/L μ)
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) _ tlog
    filter_upwards [good,growth.eventually_gt_atTop 0] with μ h hl
    have re : (∫ x in orbShell μ,(T μ x).re) = (∫ x in orbShell μ,T μ x).re :=
      integral_re (theorem_data μ h.1 h.2).1
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hl,abs_mul,abs_of_pos cart_weight_pos,re]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) cart_weight_pos.le) hl.le
  have final := (dt.sub tt).sub gLog
  convert final.congr' ?_ using 1
  · unfold Gauge.slopeConstant
    congr 1
    ring
  filter_upwards [good] with μ h
  rw [(theorem_data μ h.1 h.2).2.2]
  dsimp only [L]
  ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_vector_bubble_log
