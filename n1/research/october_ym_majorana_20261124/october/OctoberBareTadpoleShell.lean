-- SPDX-License-Identifier: Apache-2.0
import OctoberBareVectorTadpole
import YM.Next.STATIONARY.OneLoop.MomentumIntegral

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Filter Set MeasureTheory Metric YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson
  YM.Bloch YM.Laurent YM.Stationary YM.Stationary.Audience Matrix
open scoped Topology BigOperators ContDiff

/-- Exact four-dimensional radial integrals on the source annulus with its torus
    normalization. The regulator power integrates to a finite constant. -/
theorem tadpole_shell_price (μ : ℝ) (pos : 0<μ) (small : μ≤1) :
    cartWeight*(∫ x : Gaia in orbShell μ, (‖x‖^2)⁻¹)=(1-μ^2)/(16*Real.pi^2) ∧
    cartWeight*(∫ x : Gaia in orbShell μ, μ^20*(‖x‖^24)⁻¹)=(1-μ^20)/(160*Real.pi^2) := by
  have nonzero (x : ℝ) (hx : x∈uIcc μ 1) : x≠0 := by
    rw [uIcc_of_le small] at hx
    exact (pos.trans_le hx.1).ne'
  have avoid : (0:ℝ)∉uIcc μ 1 := fun h => nonzero 0 h rfl
  constructor
  · rw [shell_turn μ pos small (fun x => (x^2)⁻¹),
      intervalIntegral.integral_congr (g:=fun x : ℝ => x)]
    · rw [integral_id]
      unfold cartWeight
      field_simp [Real.pi_ne_zero]
      ring
    · intro x hx
      field_simp [nonzero x hx]
  · rw [integral_const_mul,shell_turn μ pos small (fun x => (x^24)⁻¹),
      intervalIntegral.integral_congr (g:=fun x : ℝ => x^(-21:ℤ))]
    · rw [integral_zpow (n:=(-21:ℤ)) (Or.inr ⟨by norm_num,avoid⟩)]
      unfold cartWeight
      norm_num
      field_simp [Real.pi_ne_zero,pos.ne']
      ring
    · intro x hx
      field_simp [nonzero x hx]

private theorem shell_majorant (f : Gaia→ℂ) (μ B K : ℝ) (pos : 0<μ) (small : μ≤1)
    (bound : ∀ x ∈ orbShell μ, ‖f x‖≤B/‖x‖^2+K*μ^20/‖x‖^24) :
    cartWeight*‖∫ x in orbShell μ, f x‖ ≤
      B*(1-μ^2)/(16*Real.pi^2)+K*(1-μ^20)/(160*Real.pi^2) := by
  have radial (n : ℕ) : IntegrableOn (fun x : Gaia => (‖x‖^n)⁻¹) (orbShell μ) volume := by
    simpa using geoS pos (fun _=>1) continuous_const n
  have one := (radial 2).const_mul B
  have two := ((radial 24).const_mul (μ^20)).const_mul K
  have upper : ‖∫ x in orbShell μ,f x‖ ≤ ∫ x : Gaia in orbShell μ,
      B*(‖x‖^2)⁻¹ + K*(μ^20*(‖x‖^24)⁻¹) := by
    apply norm_integral_le_of_norm_le (one.add two)
    filter_upwards [ae_restrict_mem (μ:=volume) (shell_meas (μ:=μ))] with x hx
    exact (bound x hx).trans_eq (by simp only [Pi.add_apply,div_eq_mul_inv]; ring)
  obtain ⟨first,second⟩ := tadpole_shell_price μ pos small
  apply (mul_le_mul_of_nonneg_left upper cart_weight_pos.le).trans_eq
  rw [integral_add one two,integral_const_mul,integral_const_mul]
  linear_combination B*first+K*second

private theorem bounded_log_zero (f : ℝ → ℝ) (C : ℝ)
    (bound : ∀ μ,0<μ → μ≤1 → |f μ|≤C) :
    Tendsto (fun μ => f μ/Real.log μ⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have growth : Tendsto (fun μ : ℝ => Real.log μ⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g:=fun μ => C/Real.log μ⁻¹) (Eventually.of_forall fun _ => dist_nonneg)
  · filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds (by norm_num : (0:ℝ)<1)).filter_mono
        nhdsWithin_le_nhds, growth.eventually_gt_atTop 0] with μ pos small logpos
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos logpos]
    exact div_le_div_of_nonneg_right (bound μ pos small) logpos.le
  · exact tendsto_const_nhds.div_atTop growth

private theorem single_tadpole_integrable {G : Gauge} {α : Type} [Fintype α] [DecidableEq α]
    (u : α) (b : G.ColorIndex) (μ σ : ℝ) (mass : 0<μ) (hs : 0<σ)
    (F : Film (Fslot G) α α) (live : Play F σ)
    (tab : ∀ x : Track,F.tab (axes x) = throne μ (axes x) • 1) :
    let S : Burst Gaia (Fslot G) := ⟨exileE,fun _=>step 0,fun _=>(coord 1,b)⟩
    IntegrableOn (fun x => flareY 2 (fun t => (upperJet S (fun _=>F) x t).trace))
      (orbShell μ) volume := by
  intro S
  let a : Fslot G := (coord 1,b)
  let R (z : GlideTrack) := trace (ashR F a z)
  let W (k : Track) := (F.tab (axes k)) u u
  have eqW (k : Track) : W k=throne μ (axes k) := by
    dsimp only [W]
    rw [tab]
    simp
  have nz (k : Track) : W k≠0 := by
    rw [eqW]
    exact norm_pos_iff.mp ((mul_pos (by norm_num) (peb_pos _ mass)).trans_le (throne_pays (axes_real _) mass))
  have analytic : ContDiff ℝ ω R := contDiff_iff_contDiffAt.mpr (fun z =>
    ContDiffAt.sum (s:=Finset.univ) (f:=fun i z=> ashR F a z i i) (n:=ω)
      (fun i _ => (archiveR live hs z a i i).contDiffAt))
  have weight : ContDiff ℝ ω W := contDiff_iff_contDiffAt.mpr fun k => (live.tab.craft hs k u u).contDiffAt
  have coords : ContDiff ℝ ω (exileE : Gaia → Track) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).contDiff
  let h (z : ℝ×Gaia) := (W (exileE z.2))⁻¹*R (z.1 • step (0:Axis),exileE z.2)
  have smooth : ContDiff ℝ ω h := by
    apply ContDiff.mul
    · exact ((weight.comp coords).comp contDiff_snd).inv (fun z=>nz _)
    · exact analytic.comp ((contDiff_fst.smul contDiff_const).prodMk (coords.comp contDiff_snd))
  have value (x : Gaia) (t : ℝ) : (upperJet S (fun _=>F) x t).trace=h (t,x) := by
    simp only [upperJet,carre,storm,oozeY,springM,S]
    let k := exileE x
    change trace ((F.tab (axes k))⁻¹*F.arch a a (-axes (t • step (0:Axis))) (axes (t • step (0:Axis))) (axes k))=_
    rw [tab,inverse_stamp _ (by rw [← eqW]; exact nz _),Matrix.smul_mul,Matrix.one_mul,
      Matrix.trace_smul,smul_eq_mul]
    change _=(W k)⁻¹*_
    rw [eqW]
  have jet (x : Gaia) : flareY 2 (fun t => (upperJet S (fun _=>F) x t).trace) =
      plunge (plunge h) (0,x) := by
    rw [funext (value x),plunge_dive]
    rfl
  simp_rw [jet]
  exact (astute _ ((plunge_green _ (plunge_green _ smooth)).continuous.comp
    (continuous_const.prodMk continuous_id))).mono_set (fun _ hx=> shell_on hx)

/-- The separate vector and ghost tadpole shell integrals and their
    determinant-weighted combination have zero normalized logarithmic coefficient. -/
theorem bare_tadpole_shell_zero {G : Gauge} {H : Jar G} {σ A : ℝ} (b : G.ColorIndex)
    (hs : 0<σ) (fees : H.fees σ A) (bare : H.grey) (simple : G.Simple) :
    let S : Burst Gaia (Fslot G) := ⟨exileE,fun _=>step 0,fun _=>(coord 1,b)⟩
    let v (μ : ℝ) (x : Gaia) := flareY 2 (fun t => (upperJet S (fun _=>massif G μ H.cast) x t).trace)
    let g (μ : ℝ) (x : Gaia) := flareY 2 (fun t => (upperJet S (fun _=>coring G μ) x t).trace)
    let K := |G.casimir| *(31680*16^14+2640*16^13)
    ∃ B : ℝ, 0≤B ∧
      (∀ μ : ℝ, 0<μ → μ≤1 → IntegrableOn (v μ) (orbShell μ) volume ∧
        IntegrableOn (g μ) (orbShell μ) volume) ∧
      (∀ μ : ℝ, 0<μ → μ≤1 →
        cartWeight*‖∫ x in orbShell μ, v μ x‖ ≤
          B*(1-μ^2)/(16*Real.pi^2)+4*K*(1-μ^20)/(160*Real.pi^2) ∧
        cartWeight*‖∫ x in orbShell μ, g μ x‖ ≤ K*(1-μ^20)/(160*Real.pi^2) ∧
        cartWeight*‖∫ x in orbShell μ, (1/4:ℂ)*v μ x-(1/2:ℂ)*g μ x‖ ≤
          B*(1-μ^2)/(64*Real.pi^2)+K*(1-μ^20)/(320*Real.pi^2)) ∧
      Tendsto (fun μ : ℝ => cartWeight*‖∫ x in orbShell μ,v μ x‖/Real.log μ⁻¹)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun μ : ℝ => cartWeight*‖∫ x in orbShell μ,g μ x‖/Real.log μ⁻¹)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun μ : ℝ => cartWeight*‖∫ x in orbShell μ,(1/4:ℂ)*v μ x-(1/2:ℂ)*g μ x‖/
        Real.log μ⁻¹) (𝓝[>] 0) (𝓝 0) := by
  intro S v g K
  obtain ⟨B,pB,bound⟩ := bare_vector_tadpole_annulus hs fees bare simple
  have pK : 0≤K := by dsimp only [K]; positivity
  have estimates (μ : ℝ) (pos : 0<μ) (small : μ≤1) :
      cartWeight*‖∫ x in orbShell μ, v μ x‖ ≤
          B*(1-μ^2)/(16*Real.pi^2)+4*K*(1-μ^20)/(160*Real.pi^2) ∧
      cartWeight*‖∫ x in orbShell μ, g μ x‖ ≤ K*(1-μ^20)/(160*Real.pi^2) ∧
      cartWeight*‖∫ x in orbShell μ, (1/4:ℂ)*v μ x-(1/2:ℂ)*g μ x‖ ≤
          B*(1-μ^2)/(64*Real.pi^2)+K*(1-μ^20)/(320*Real.pi^2) := by
    have wave (x : Gaia) (hx : x∈orbShell μ) := bound S b x μ pos small
      (cradleFront _ (shell_on hx)) hx.1.le rfl rfl
    have vg := shell_majorant (v μ) μ B (4*K) pos small (fun x hx =>
      (wave x hx).1.trans_eq (by change _=B/(flay (S.lens x))^2+(4*K)*μ^20/(flay (S.lens x))^24; dsimp only [K]; ring))
    have gh := shell_majorant (g μ) μ 0 K pos small (fun x hx => by
      rw [_root_.zero_div,zero_add]
      exact bare_tadpole_annulus G simple S b x μ pos small (cradleFront _ (shell_on hx)) hx.1.le rfl rfl)
    have wt := shell_majorant (fun x=> (1/4:ℂ)*v μ x-(1/2:ℂ)*g μ x) μ (B/4) (K/2) pos small
      (fun x hx => (wave x hx).2.trans_eq (by
        change _=(B/4)/(flay (S.lens x))^2+(K/2)*μ^20/(flay (S.lens x))^24
        dsimp only [K]
        ring))
    exact And.intro vg (And.intro (by simpa only [zero_mul,_root_.zero_div,zero_add] using gh) (wt.trans_eq (by ring)))
  have cap (c z d : ℝ) (hc : 0≤c) (hz : 0≤z) (hd : 0≤d) : c*(1-z)/d≤c/d := by
    apply div_le_div_of_nonneg_right _ hd
    nlinarith only [mul_nonneg hc hz]
  refine ⟨B,pB,?_,fun μ p h => estimates μ p h,?_,?_,?_⟩
  · intro μ pos small
    let τ := min σ (μ*(1/128:ℝ))
    have width : 0<τ := lt_min hs (by positivity)
    have tabs (k : Track) := bare_final_symbols hs fees bare pos small
      (YM.Work.F07.realStrip _ width (axes_real k))
    constructor
    · exact single_tadpole_integrable (coord 1,b) b μ τ pos width (massif G μ H.cast)
        (massif_green pos small (min_le_right ..) (fees.live.mono (min_le_left ..))) (fun k => (tabs k).1)
    · exact single_tadpole_integrable (vac,b) b μ (μ*(1/128:ℝ)) pos (by positivity) (coring G μ)
        (flake pos small) (fun k => (tabs k).2)
  · apply bounded_log_zero _ (B/(16*Real.pi^2)+4*K/(160*Real.pi^2))
    intro μ p h
    rw [abs_of_nonneg (mul_nonneg cart_weight_pos.le (norm_nonneg _))]
    apply (estimates μ p h).1.trans
    exact add_le_add (cap _ _ _ pB (sq_nonneg μ) (by positivity))
      (cap _ _ _ (by positivity) (by positivity) (by positivity))
  · apply bounded_log_zero _ (K/(160*Real.pi^2))
    intro μ p h
    rw [abs_of_nonneg (mul_nonneg cart_weight_pos.le (norm_nonneg _))]
    apply (estimates μ p h).2.1.trans
    exact cap _ _ _ pK (by positivity) (by positivity)
  · apply bounded_log_zero _ (B/(64*Real.pi^2)+K/(320*Real.pi^2))
    intro μ p h
    rw [abs_of_nonneg (mul_nonneg cart_weight_pos.le (norm_nonneg _))]
    apply (estimates μ p h).2.2.trans
    exact add_le_add (cap _ _ _ pB (sq_nonneg μ) (by positivity))
      (cap _ _ _ (by positivity) (by positivity) (by positivity))

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.tadpole_shell_price
#print axioms OctoberRecovery.Stationary.bare_tadpole_shell_zero
