-- SPDX-License-Identifier: Apache-2.0
import OctoberGhostAnnulusPhysical
import YM.Next.STATIONARY.OneLoop.MomentumIntegral

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace OctoberRecovery.Stationary
open Function Filter Set MeasureTheory YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson
  YM.Bloch YM.Laurent YM.Stationary YM.Stationary.Audience Matrix
open scoped BigOperators Topology

private def probes {G : Gauge} (b : G.ColorIndex) : Burst Gaia (Fslot G) :=
  ⟨exileE,fun _ => step 0,fun _ => (coord 1,b)⟩

/-- Raw second external derivative of the ghost color trace, with the massless
    Wilson-lattice bubble subtracted at identical incoming and outgoing momenta. -/
def markedGhostError {G : Gauge} (b : G.ColorIndex) (μ : ℝ) (x : Gaia) : ℂ :=
  let k := axes (exileE x)
  flareY 2 (fun t : ℝ =>
    let p := axes (t • step (0:Axis) : Track)
    (lowerJet (probes b) (fun _ => coring G μ) x t).trace -
      4*(G.casimir:ℂ)*(Real.sin (x 1):ℂ)^2/(stone k*stone (k+p)))

private def wilsonSymbol (x : Gaia) : ℝ := ∑ j : Axis, (2-2*Real.cos (x j))

private def scalarForm (G : Gauge) (μ : ℝ) (z : ℝ×Gaia) : ℂ :=
  let s := wilsonSymbol z.2
  let q := s+2*(Real.cos (z.2 0)-Real.cos (z.2 0+z.1))
  let a := (s+μ^2)⁻¹
  let b := (q+μ^2)⁻¹
  Complex.ofReal (4*G.casimir*(Real.sin (z.2 1))^2*
    ((1-μ^20*a*b*(a^2+a*b+b^2)*(a^6+a^3*b^3+b^6))^2 /
      ((s+μ^20*a^9)*(q+μ^20*b^9)) - 1/(s*q)))

private theorem error_scalar {G : Gauge} (simple : G.Simple) (b : G.ColorIndex) {μ : ℝ}
    (hm : 0 < μ) (small : μ ≤ 1) (x : Gaia) :
    markedGhostError b μ x = flareY 2 (fun t => scalarForm G μ (t,x)) := by
  unfold markedGhostError
  apply congrArg (flareY 2)
  funext t
  let k := axes (exileE x)
  let p := axes (t • step (0:Axis) : Track)
  have sk : stone k = (wilsonSymbol x : ℂ) := stone_cos (exileE x)
  have sq : stone (k+p) = ((wilsonSymbol x+2*(Real.cos (x 0)-Real.cos (x 0+t)):ℝ):ℂ) := by
    change stone (axes (exileE x)+axes (t • step (0:Axis) : Track)) = _
    rw [← axes_solid, stone_shift,sk,← Complex.ofReal_add]
    rfl
  rw [bare_ghost_bubble (probes b) b x t μ hm small simple rfl rfl]
  change 4*(G.casimir:ℂ)*(Real.sin (x 1):ℂ)^2*
    (1-(μ:ℂ)^20*(soda μ k)⁻¹*(soda μ (k+p))⁻¹*
      (((soda μ k)⁻¹)^2+(soda μ k)⁻¹*(soda μ (k+p))⁻¹+((soda μ (k+p))⁻¹)^2)*
      (((soda μ k)⁻¹)^6+((soda μ k)⁻¹)^3*((soda μ (k+p))⁻¹)^3+((soda μ (k+p))⁻¹)^6))^2 /
     (throne μ k*throne μ (k+p)) - _ = _
  unfold throne satin damp soda scalarForm
  rw [sk,sq]
  push_cast
  have ninth (w : ℂ) : (μ:ℂ)^2*((μ:ℂ)^2*w⁻¹)^9=(μ:ℂ)^20*(w⁻¹)^9 := by ring
  rw [ninth,ninth]
  ring

private theorem scalar_smooth (G : Gauge) {μ : ℝ} (hm : 0 < μ) (x : Gaia)
    (positive : 0 < wilsonSymbol x) :
    ContDiffAt ℝ 2 (scalarForm G μ) (0,x) := by
  let s (z : ℝ×Gaia) := wilsonSymbol z.2
  let q (z : ℝ×Gaia) := s z+2*(Real.cos (z.2 0)-Real.cos (z.2 0+z.1))
  have sk : ContDiff ℝ 2 s := by unfold s wilsonSymbol; fun_prop
  have sq : ContDiff ℝ 2 q := by unfold q; fun_prop
  have q0 : q (0,x)=s (0,x) := by simp [q]
  have hs : 0 < s (0,x) := positive
  have a : 0 < s (0,x)+μ^2 := by positivity
  have d : 0 < s (0,x)+μ^20*(s (0,x)+μ^2)⁻¹^9 := by positivity
  let H (z : ℝ×Gaia) : ℝ := 4*G.casimir*(Real.sin (z.2 1))^2*
    ((1-μ^20*(s z+μ^2)⁻¹*(q z+μ^2)⁻¹*
      (((s z+μ^2)⁻¹)^2+(s z+μ^2)⁻¹*(q z+μ^2)⁻¹+((q z+μ^2)⁻¹)^2)*
      (((s z+μ^2)⁻¹)^6+((s z+μ^2)⁻¹)^3*((q z+μ^2)⁻¹)^3+((q z+μ^2)⁻¹)^6))^2 /
      ((s z+μ^20*(s z+μ^2)⁻¹^9)*(q z+μ^20*(q z+μ^2)⁻¹^9)) -
        1/(s z*q z))
  change ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ H) (0,x)
  apply Complex.ofRealCLM.contDiff.contDiffAt.comp (0,x)
  dsimp only [H]
  fun_prop (disch := first | (simp only [q0]; positivity) | exact a.ne' | exact d.ne')

private theorem plunge_smooth_at {f : ℝ×Gaia → ℂ} {z : ℝ×Gaia} {n : ℕ}
    (h : ContDiffAt ℝ (n+1:ℕ) f z) : ContDiffAt ℝ n (plunge f) z := by
  let U (p : ℝ×Gaia) (t : ℝ) := f (t,p.2)
  have hu : ContDiffAt ℝ (n+1:ℕ) (Function.uncurry U) (z,z.1) :=
    h.comp (z,z.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  have hd : ContDiffAt ℝ n (fun w : ℝ×Gaia => fderiv ℝ (U w) w.1) z :=
    hu.fderiv contDiffAt_fst (by simp)
  exact hd.clm_apply (contDiffAt_const (c:=1))

private theorem error_continuous {G : Gauge} (simple : G.Simple) (b : G.ColorIndex)
    {μ r : ℝ} (hm : 0 < μ) (small : μ ≤ 1) (hr : 0 < r) :
    ContinuousOn (markedGhostError b μ) (orbShell r) := by
  intro x hx
  have price : (shadeK (axes (exileE x)))^2 = wilsonSymbol x := by
    exact_mod_cast (stone_real (axes_real (exileE x))).symm.trans (stone_cos (exileE x))
  have lower := (shadeK_rectangle _ (cradleFront _ (shell_on hx))).1
  have positive : 0<flay (exileE x) := hr.trans hx.1
  have hs := (by positivity : 0 < (flay (exileE x))^2/16).trans_le lower
  rw [price] at hs
  have q := plunge_smooth_at (n:=0) (plunge_smooth_at (n:=1) (scalar_smooth G hm x hs))
  have scalar (y : Gaia) : markedGhostError b μ y = plunge (plunge (scalarForm G μ)) (0,y) := by
    rw [error_scalar simple b hm small,plunge_dive]
    rfl
  rw [funext scalar]
  exact (q.continuousAt.comp (f:=fun y : Gaia => ((0:ℝ),y))
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem polar_twentyfour {r : ℝ} (hr : 0 < r) (one : r ≤ 1) :
    (∫ x : Gaia in orbShell r, (‖x‖^24)⁻¹) = Real.pi^2/10 * (r⁻¹^20-1) := by
  have out : (0:ℝ) ∉ Set.uIcc r 1 := by
    rw [Set.uIcc_of_le one]
    exact fun h=>hr.not_ge h.1
  rw [shell_turn r hr one (fun y => (y^24)⁻¹),
    intervalIntegral.integral_congr (g:=fun y : ℝ => y^(-21:ℤ)),
    integral_zpow (n:=(-21:ℤ)) (Or.inr ⟨by norm_num,out⟩)]
  · norm_num
    field_simp [hr.ne']
    ring
  · intro y hy
    have ne : y ≠ 0 := fun h => out (h ▸ hy)
    field_simp [ne]

/-- Unnormalized four-dimensional Lebesgue angular factor for the marked raw
    bubble. Integrability follows from its explicit rational Wilson symbol. -/
theorem bare_ghost_shell_integral (G : Gauge) (simple : G.Simple) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : G.ColorIndex) {μ r R : ℝ}, 0 < μ → μ ≤ r → r ≤ R → R ≤ 1 →
      let A := orbShell r \ orbShell R
      IntegrableOn (markedGhostError b μ) A volume ∧
      (∫ x in A, ‖markedGhostError b μ x‖) ≤ C*Real.pi^2*μ^20*(r⁻¹^20-R⁻¹^20)/10 := by
  obtain ⟨C,hC,cap⟩ := bare_ghost_annulus G simple
  refine ⟨C,hC,?_⟩
  intro b μ r R hm hmr hrR hR A
  have hμ := hmr.trans (hrR.trans hR)
  have hr := hm.trans_le hmr
  have geo : IntegrableOn (fun x : Gaia => (‖x‖^24)⁻¹) (orbShell r) volume := by
    simpa using geoS hr (fun _ => 1) continuous_const 24
  have sub : A ⊆ orbShell r := Set.sdiff_subset
  have rev : orbShell R ⊆ orbShell r := fun x h => ⟨hrR.trans_lt h.1,h.2⟩
  have meas : MeasurableSet A := shell_meas.diff shell_meas
  have env := (geo.mono_set sub).const_mul (C*μ^20)
  have bounds (x : Gaia) (hx : x∈A) : ‖markedGhostError b μ x‖ ≤ C*μ^20*(‖x‖^24)⁻¹ := by
    exact (cap (probes b) b x μ hm hμ (cradleFront _ (shell_on hx.1))
      (hmr.trans hx.1.1.le) rfl rfl).trans_eq (div_eq_mul_inv ..)
  have integrable : IntegrableOn (markedGhostError b μ) A volume :=
    env.mono' (((error_continuous simple b hm hμ hr).mono sub).aestronglyMeasurable meas)
      ((ae_restrict_mem (μ:=volume) meas).mono bounds)
  refine ⟨integrable,?_⟩
  calc
    _ ≤ ∫ x in A, (C*μ^20)*(‖x‖^24)⁻¹ := setIntegral_mono_on integrable.norm env meas bounds
    _ = _ := by
      rw [integral_const_mul,setIntegral_sdiff shell_meas geo rev,polar_twentyfour hr (hrR.trans hR),
        polar_twentyfour (hr.trans_le hrR) hR]
      ring

/-- Original Fourier measure and the positive one-half ghost-bubble coefficient
    from the raw external derivative in the determinant tally. -/
theorem bare_ghost_normalized_shell (G : Gauge) (simple : G.Simple) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : G.ColorIndex) {μ r R : ℝ}, 0 < μ → μ ≤ r → r ≤ R → R ≤ 1 →
      |cartWeight/2 * (∫ x in orbShell r \ orbShell R,(markedGhostError b μ x).re)| ≤
      C*μ^20*(r⁻¹^20-R⁻¹^20)/(320*Real.pi^2) := by
  obtain ⟨C,hC,est⟩ := bare_ghost_shell_integral G simple
  refine ⟨C,hC,?_⟩
  intro b μ r R hm hmr hrR hR
  obtain ⟨integ, bound⟩ := est b hm hmr hrR hR
  have projected : |∫ x in orbShell r \ orbShell R,(markedGhostError b μ x).re| ≤
      ∫ x in orbShell r \ orbShell R,‖markedGhostError b μ x‖ := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae integ.re.norm integ.norm
    exact Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (Complex.abs_re_le_norm _)
  rw [abs_mul,abs_of_pos (half_pos cart_weight_pos)]
  apply (mul_le_mul_of_nonneg_left (projected.trans bound) (half_pos cart_weight_pos).le).trans_eq
  unfold cartWeight
  field_simp [Real.pi_ne_zero]
  ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_ghost_normalized_shell
#print axioms OctoberRecovery.Stationary.bare_ghost_shell_integral
