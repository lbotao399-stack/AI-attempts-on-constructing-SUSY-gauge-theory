-- SPDX-License-Identifier: Apache-2.0
import OctoberGhostDiscretization

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace OctoberRecovery.Stationary
open Function Filter Set MeasureTheory YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson
  YM.Bloch YM.Laurent YM.Stationary YM.Stationary.Audience Matrix
open scoped BigOperators Topology

def transverseGhost {G : Gauge} (b : G.ColorIndex) : Burst Gaia (Fslot G) :=
  ⟨exileE,fun _ => step 0,fun _ => (coord 1,b)⟩

def regulatedGhostJet {G : Gauge} (b : G.ColorIndex) (μ : ℝ) (x : Gaia) : ℂ :=
  flareY 2 (fun t => (lowerJet (transverseGhost b) (fun _ => coring G μ) x t).trace)

private theorem ghost_symbol_pos {x : Gaia} (positive : 0 < ‖x‖) (outer : ‖x‖≤1) : 0 < ghostSymbol x := by
  have eqn : (shadeK (axes (exileE x)))^2 = ghostSymbol x := by
    exact_mod_cast (stone_real (axes_real (exileE x))).symm.trans (stone_cos (exileE x))
  rw [← eqn]
  exact (show 0<‖x‖^2/16 by positivity).trans_le (shadeK_rectangle _ (cradleFront _ (orbs outer))).1

private theorem massless_flare (G : Gauge) (x : Gaia) (spos : 0 < ghostSymbol x) :
    let k := axes (exileE x)
    let p := fun t : ℝ => axes (t • step (0:Axis) : Track)
    let profile := fun t : ℝ => 4*(G.casimir:ℂ)*(Real.sin (x 1):ℂ)^2/(stone k*stone (k+p t))
    ContDiffAt ℝ 2 profile 0 ∧ flareY 2 profile = (masslessGhostJet G x : ℂ) := by
  intro k p profile
  let s := ghostSymbol x
  let q (t : ℝ) := s+2*(Real.cos (x 0)-Real.cos (x 0+t))
  let A := 4*G.casimir*(Real.sin (x 1))^2/s
  let f (t : ℝ) := A/q t
  have q0 : q 0 = s := by simp [q]
  have shift (t : ℝ) : stone (k+p t) = (q t:ℂ) := by
    change stone (axes (exileE x) + axes (t • step (0:Axis) : Track)) = _
    rw [← axes_solid,stone_shift,stone_cos]
    push_cast [q,s,ghostSymbol]
    rfl
  have value : profile=Complex.ofRealCLM ∘ f := by
    funext t
    change 4*(G.casimir:ℂ)*(Real.sin (x 1):ℂ)^2/(stone k*stone (k+p t)) = (A/q t : ℝ)
    rw [show stone k = (s:ℂ) from stone_cos _,shift]
    dsimp only [A]
    push_cast
    ring
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  have nz : q 0≠0 := q0 ▸ spos.ne'
  have hf : ContDiffAt ℝ 2 f 0 := by unfold f; fun_prop (disch := exact nz)
  rw [value]
  refine ⟨Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hf,?_⟩
  have q' (t : ℝ) : HasDerivAt q (2*Real.sin (x 0+t)) t := by
    have h := (Real.hasDerivAt_cos (x 0+t)).comp t ((hasDerivAt_id t).const_add (x 0))
    convert (hasDerivAt_const t s).add (((hasDerivAt_const t (Real.cos (x 0))).sub h).const_mul 2) using 1 <;> first | rfl | ring
  have df (t : ℝ) (ht : q t≠0) : deriv f t = -A*(2*Real.sin (x 0+t))/(q t)^2 := by
    apply ((hasDerivAt_const t A).div (q' t) ht).deriv.trans
    ring
  have near : deriv f =ᶠ[𝓝 0] fun t => -A*(2*Real.sin (x 0+t))/(q t)^2 :=
    (hq.continuous.continuousAt.eventually_ne nz).mono df
  have sine := (Real.hasDerivAt_sin (x 0+0)).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add (x 0))
  have H := (((sine.const_mul 2).const_mul (-A)).div ((q' 0).pow 2) (pow_ne_zero 2 nz)).deriv
  change iteratedFDeriv ℝ 2 (Complex.ofRealCLM ∘ f) 0 1 = _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hf le_rfl]
  change ((iteratedFDeriv ℝ 2 f 0 (fun _ => 1) : ℝ):ℂ) = _
  rw [← iteratedDeriv_eq_iteratedFDeriv]
  congr 1
  rw [iteratedDeriv_succ,iteratedDeriv_one,near.deriv_eq]
  refine H.trans ?_
  simp only [Pi.pow_apply,Function.comp_apply]
  simp only [q0,add_zero,mul_one]
  dsimp only [A,masslessGhostJet]
  change _=4*G.casimir*(_/s^3+_/s^4)
  field_simp [show s≠0 from spos.ne']
  ring

/-- Identify the two independently differentiated matrix- and lattice-scalar observables. -/
theorem regulated_ghost_split {G : Gauge} (simple : G.Simple) (b : G.ColorIndex) {μ : ℝ}
    (hm : 0<μ) (sm : μ≤1) (x : Gaia) (positive : 0<‖x‖) (outer : ‖x‖≤1) :
    regulatedGhostJet b μ x = markedGhostError b μ x + (masslessGhostJet G x:ℂ) := by
  let k := axes (exileE x)
  let p (t : ℝ) := axes (t • step (0:Axis) : Track)
  let V (t : ℝ) := (lowerJet (transverseGhost b) (fun _ => coring G μ) x t).trace
  let L (t : ℝ) := 4*(G.casimir:ℂ)*(Real.sin (x 1):ℂ)^2/(stone k*stone (k+p t))
  let s := ghostSymbol x
  let q (t : ℝ) := s+2*(Real.cos (x 0)-Real.cos (x 0+t))
  let a := (s+μ^2)⁻¹
  let d (t : ℝ) := (q t+μ^2)⁻¹
  let v (t : ℝ) := 4*G.casimir*(Real.sin (x 1))^2 *
    (1-μ^20*a*d t*(a^2+a*d t+(d t)^2)*(a^6+a^3*(d t)^3+(d t)^6))^2 /
    ((s+μ^20*a^9)*(q t+μ^20*(d t)^9))
  have s0 : stone k=(s:ℂ) := stone_cos _
  have st (t : ℝ) : stone (k+p t) = (q t:ℂ) := by
    change stone (axes (exileE x)+axes (t • step (0:Axis) : Track)) = _
    rw [← axes_solid,stone_shift,s0,← Complex.ofReal_add]
    rfl
  have val : V=Complex.ofRealCLM ∘ v := by
    funext t
    unfold V
    rw [bare_ghost_bubble (transverseGhost b) b x t μ hm sm simple rfl rfl]
    change 4*(G.casimir:ℂ)*(Real.sin (x 1):ℂ)^2*
      (1-(μ:ℂ)^20*(soda μ k)⁻¹*(soda μ (k+p t))⁻¹*
        (((soda μ k)⁻¹)^2+(soda μ k)⁻¹*(soda μ (k+p t))⁻¹+((soda μ (k+p t))⁻¹)^2)*
        (((soda μ k)⁻¹)^6+((soda μ k)⁻¹)^3*((soda μ (k+p t))⁻¹)^3+((soda μ (k+p t))⁻¹)^6))^2 /
       (throne μ k*throne μ (k+p t)) = (v t:ℂ)
    unfold throne satin damp soda
    rw [s0,st]
    dsimp only [v,a,d]
    push_cast
    have ninth (w : ℂ) : (μ:ℂ)^2*((μ:ℂ)^2*w⁻¹)^9=(μ:ℂ)^20*(w⁻¹)^9 := by ring
    rw [ninth,ninth]
  have hs : 0<s := ghost_symbol_pos positive outer
  have q0 : q 0=s := by simp [q]
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  have hv : ContDiffAt ℝ 2 v 0 := by
    dsimp only [v,a,d]
    fun_prop (disch := (simp only [q0]; positivity))
  have reg : ContDiffAt ℝ 2 V 0 := val ▸ Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hv
  obtain ⟨hL,eqn⟩ := massless_flare G x hs
  change ContDiffAt ℝ 2 L 0 at hL
  change flareY 2 L = _ at eqn
  rw [← eqn]
  change iteratedFDeriv ℝ 2 V 0 1 = iteratedFDeriv ℝ 2 (V-L) 0 1 + iteratedFDeriv ℝ 2 L 0 1
  rw [iteratedFDeriv_sub_apply reg hL,_root_.sub_apply,sub_add_cancel]

private theorem ghost_radial_two {r : ℝ} (hr : 0<r) (one : r≤1) :
    (∫ x : Gaia in orbShell r,(‖x‖^2)⁻¹)=Real.pi^2*(1-r^2) := by
  rw [shell_turn r hr one (fun y => (y^2)⁻¹),
    intervalIntegral.integral_congr (g:=fun y : ℝ => y)]
  · rw [integral_id]
    ring
  · intro y hy
    rw [uIcc_of_le one] at hy
    field_simp [(hr.trans_le hy.1).ne']

/-- Absolute shell error for the original regulated ghost bubble, compared with
    its continuum color channel, including both endpoints and the regulator. -/
theorem regulated_ghost_continuum_shell (G : Gauge) (simple : G.Simple) :
    ∃ C : ℝ, 0≤C ∧ ∀ (b : G.ColorIndex) {μ r R : ℝ}, 0<μ → μ≤r → r≤R → R≤1 →
      let A := orbShell r \ orbShell R
      IntegrableOn (regulatedGhostJet b μ) A volume ∧
      (∫ x in A, ‖regulatedGhostJet b μ x - (continuumGhostJet G x:ℂ)‖) ≤
        616*|G.casimir| *Real.pi^2*(R^2-r^2)+C*Real.pi^2*μ^20*(r⁻¹^20-R⁻¹^20)/10 := by
  obtain ⟨C,hC,base⟩ := bare_ghost_shell_integral G simple
  refine ⟨C,hC,?_⟩
  intro b μ r R hm hmr hrR hR A
  have hr := hm.trans_le hmr
  have hμ := hmr.trans (hrR.trans hR)
  have sub : A ⊆ orbShell r := Set.sdiff_subset
  have rev : orbShell R ⊆ orbShell r := fun _ h => ⟨hrR.trans_lt h.1,h.2⟩
  have meas : MeasurableSet A := shell_meas.diff shell_meas
  obtain ⟨eint,ebound⟩ := base b hm hmr hrR hR
  let D (x : Gaia) := masslessGhostJet G x-continuumGhostJet G x
  have geo : IntegrableOn (fun x : Gaia => (‖x‖^2)⁻¹) (orbShell r) volume := by
    simpa using geoS hr (fun _=>1) continuous_const 2
  have env := (geo.mono_set sub).const_mul (616*|G.casimir|)
  have dom x (hx : x∈A) : ‖D x‖ ≤ (616*|G.casimir|)*(‖x‖^2)⁻¹ := by
    rw [Real.norm_eq_abs]
    exact (massless_ghost_scalar_bound G (hr.trans hx.1.1) hx.1.2).trans_eq (div_eq_mul_inv ..)
  have measurable : Measurable D := by
    unfold D masslessGhostJet continuumGhostJet ghostSymbol opJen jetMix
    simp_rw [springTouch]
    fun_prop
  have di : IntegrableOn D A volume :=
    env.mono' measurable.aestronglyMeasurable ((ae_restrict_mem (μ:=volume) meas).mono dom)
  have wholeU : IntegrableOn (continuumGhostJet G) (orbShell r) volume :=
    ((joy_paid hr (springAx 1) 2).neg.add ((joy_meal hr 1 0).const_mul 4)).const_mul (8*G.casimir)
  have ui : IntegrableOn (continuumGhostJet G) A volume := wholeU.mono_set sub
  have sum (x : Gaia) (hx : x∈A) :
      regulatedGhostJet b μ x = markedGhostError b μ x + (D x:ℂ) + (continuumGhostJet G x:ℂ) := by
    rw [regulated_ghost_split simple b hm hμ x (hr.trans hx.1.1) hx.1.2]
    dsimp only [D]
    push_cast
    ring
  have ri : IntegrableOn (regulatedGhostJet b μ) A volume :=
    ((eint.add di.ofReal).add ui.ofReal).congr ((ae_restrict_mem (μ:=volume) meas).mono
      (fun x hx => (sum x hx).symm))
  refine ⟨ri,?_⟩
  have raw := (eint.norm.add di.norm)
  have localBound (x : Gaia) (hx : x∈A) :
      ‖regulatedGhostJet b μ x - (continuumGhostJet G x:ℂ)‖ ≤ ‖markedGhostError b μ x‖+‖D x‖ := by
    rw [sum x hx,add_sub_cancel_right]
    exact (norm_add_le ..).trans_eq (by rw [Complex.norm_real])
  have single : (∫ x in A,‖D x‖) ≤ 616*|G.casimir| *Real.pi^2*(R^2-r^2) := by
    apply (setIntegral_mono_on di.norm env meas dom).trans_eq
    rw [integral_const_mul,setIntegral_sdiff shell_meas geo rev,ghost_radial_two hr (hrR.trans hR),
      ghost_radial_two (hr.trans_le hrR) hR]
    ring
  have estimate := setIntegral_mono_on ((ri.sub ui.ofReal).norm) raw meas localBound
  calc
    _ ≤ ∫ x in A, ‖markedGhostError b μ x‖+‖D x‖ := estimate
    _ = (∫ x in A, ‖markedGhostError b μ x‖)+(∫ x in A, ‖D x‖) := integral_add eint.norm di.norm
    _ ≤ _ := (add_le_add ebound single).trans_eq (add_comm ..)

/-- The original regulated ghost alone pays its signed part of the Wilson logarithm. -/
theorem regulated_ghost_paid_log (G : Gauge) (simple : G.Simple) :
    ∃ C : ℝ, 0≤C ∧ ∀ (b : G.ColorIndex) {μ r R : ℝ}, 0<μ → μ≤r → r≤R → R≤1 →
      |cartWeight/2*(∫ x in orbShell r \ orbShell R,(regulatedGhostJet b μ x).re)+
        G.casimir/(24*Real.pi^2)*Real.log (R/r)| ≤
        77*|G.casimir|/(4*Real.pi^2)*(R^2-r^2) +
        C*μ^20/(320*Real.pi^2)*(r⁻¹^20-R⁻¹^20) := by
  obtain ⟨C,hC,estimate⟩ := regulated_ghost_continuum_shell G simple
  refine ⟨C,hC,?_⟩
  intro b μ r R hm hmr hrR hR
  let A := orbShell r \ orbShell R
  obtain ⟨ri,bound⟩ := estimate b hm hmr hrR hR
  have hr := hm.trans_le hmr
  have wholeU : IntegrableOn (continuumGhostJet G) (orbShell r) volume :=
    ((joy_paid hr (springAx 1) 2).neg.add ((joy_meal hr 1 0).const_mul 4)).const_mul (8*G.casimir)
  have ui : IntegrableOn (continuumGhostJet G) A volume := wholeU.mono_set Set.sdiff_subset
  have ireal : IntegrableOn (fun x => (regulatedGhostJet b μ x).re) A volume := ri.re
  have subIntegral : (∫ x in A,(regulatedGhostJet b μ x).re-continuumGhostJet G x) =
      (∫ x in A,(regulatedGhostJet b μ x).re)-(∫ x in A,continuumGhostJet G x) := integral_sub ireal ui
  have projected :
      |∫ x in A,(regulatedGhostJet b μ x).re-continuumGhostJet G x| ≤
        ∫ x in A,‖regulatedGhostJet b μ x-(continuumGhostJet G x:ℂ)‖ := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (ireal.sub ui).norm (ri.sub ui.ofReal).norm
    refine Eventually.of_forall fun x => ?_
    change ‖(regulatedGhostJet b μ x).re-continuumGhostJet G x‖ ≤ ‖regulatedGhostJet b μ x-(continuumGhostJet G x:ℂ)‖
    rw [Real.norm_eq_abs]
    exact (show |(regulatedGhostJet b μ x-(continuumGhostJet G x:ℂ)).re| ≤ _ from Complex.abs_re_le_norm _)

  have pole := continuum_ghost_log_interval G hr hrR hR
  rw [integral_const_mul] at pole
  change cartWeight * ((1/2:ℝ)*(∫ x in A,continuumGhostJet G x))=_ at pole
  change |cartWeight/2*(∫ x in A,(regulatedGhostJet b μ x).re)+_| ≤ _
  rw [show G.casimir/(24*Real.pi^2)*Real.log (R/r)= -(cartWeight/2*(∫ x in A,continuumGhostJet G x)) by linear_combination pole,
    ← sub_eq_add_neg,← mul_sub, ← subIntegral,abs_mul,
    abs_of_pos (half_pos cart_weight_pos)]
  apply (mul_le_mul_of_nonneg_left (projected.trans bound) (half_pos cart_weight_pos).le).trans_eq
  unfold cartWeight
  field_simp [Real.pi_ne_zero]
  ring

/-- At fixed positive outer radius, the actual regulated lowerJet has the
    one-loop ghost coefficient, with the source angular measure and sign. -/
theorem regulated_ghost_log_coefficient (G : Gauge) (simple : G.Simple) (b : G.ColorIndex)
    {R : ℝ} (positive : 0<R) (outer : R≤1) :
    Tendsto (fun μ : ℝ =>
      (cartWeight/2*(∫ x in orbShell μ \ orbShell R,(regulatedGhostJet b μ x).re))/Real.log (R/μ))
      (𝓝[>] 0) (𝓝 (-G.casimir/(24*Real.pi^2))) := by
  obtain ⟨C,hC,paid⟩ := regulated_ghost_paid_log G simple
  let L (μ : ℝ) := Real.log (R/μ)
  let I (μ : ℝ) := cartWeight/2*(∫ x in orbShell μ \ orbShell R,(regulatedGhostJet b μ x).re)
  let c := G.casimir/(24*Real.pi^2)
  let K := 77*|G.casimir|/(4*Real.pi^2)*R^2+C/(320*Real.pi^2)
  have grows : Tendsto L (𝓝[>] 0) atTop := by
    simpa only [L,div_eq_mul_inv,Function.comp_def] using
      (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop positive))
  have fixed : ∀ᶠ μ : ℝ in 𝓝[>] 0, |I μ+c*L μ|≤K := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds positive)] with μ hm below
    have lower : μ≤R := le_of_lt below
    have h := paid b hm le_rfl lower outer
    apply h.trans
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)
    · have pp : 0≤ C*μ^20/(320*Real.pi^2) := by positivity
      apply (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity : 0≤R⁻¹^20)) pp).trans_eq
      field_simp [(show 0<μ from hm).ne',Real.pi_ne_zero]
  rw [show -G.casimir/(24*Real.pi^2) = -c by dsimp [c]; ring]
  change Tendsto (fun μ => I μ/L μ) (𝓝[>] 0) (𝓝 (-c))
  apply (tendsto_const_nhds (x:=-c)).congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (grows.const_div_atTop K)
  filter_upwards [fixed,grows.eventually_gt_atTop 0] with μ h hl
  change dist (-c) (I μ/L μ) ≤ K/L μ
  rw [dist_comm,Real.dist_eq,sub_neg_eq_add,
    show I μ/L μ+c=(I μ+c*L μ)/L μ by field_simp [hl.ne'],abs_div,abs_of_pos hl]
  exact div_le_div_of_nonneg_right h hl.le

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.regulated_ghost_log_coefficient
#print axioms OctoberRecovery.Stationary.regulated_ghost_continuum_shell
#print axioms OctoberRecovery.Stationary.regulated_ghost_paid_log
#print axioms OctoberRecovery.Stationary.regulated_ghost_split
