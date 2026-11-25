-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonFreeEnergy
import YM.Gauge.Casimir

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson MeasureTheory Filter Set
open scoped Topology

/-- Joint large-side and weak-coupling leading pressure per positive face. -/
theorem wilson_free_energy_leading (G : Gauge) (n : ℕ → Side) (β : ℕ → ℝ)
    (size : Tendsto (fun q => (n q).val) atTop atTop) (bare : Tendsto β atTop atTop) :
    Tendsto (fun q => Real.log (partition G (n q) (β q)) /
      (6*((n q).val:ℝ)^4*Real.log (β q))) atTop (𝓝 (-(G.lieDim:ℝ)/4)) := by
  obtain ⟨C,_,bound⟩ := wilson_free_energy_bound G
  have vol : Tendsto (fun q => ((n q).val:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (n:=4) (by decide)).comp (tendsto_natCast_atTop_atTop.comp size)
  have denom : Tendsto (fun q => Real.log (β q)) atTop atTop := Real.tendsto_log_atTop.comp bare
  have top := (denom.const_div_atTop C).add (vol.const_div_atTop (G.lieDim:ℝ))
  rw [add_zero] at top
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ top
  filter_upwards [size.eventually_ge_atTop 2,bare.eventually_gt_atTop 1] with q hn hb
  have vp : 0<((n q).val:ℝ)^4 := pow_pos (by exact_mod_cast (n q).property) _
  have lp := Real.log_pos hb
  have h := div_le_div_of_nonneg_right (bound (n q) hn (β q) hb.le) lp.le
  let V := ((n q).val:ℝ)^4
  let t := Real.log (β q)
  let F := Real.log (partition G (n q) (β q))
  let d := (G.lieDim:ℝ)
  have Vp : 0<V := vp
  have tp : 0<t := lp
  rw [Real.dist_eq]
  change |F/(6*V*t)-(-d)/4| ≤ C/t+d/V
  calc
    _ = |(F/(6*V)+d/4*t)/t| := by congr 1; field_simp [Vp.ne',tp.ne']; ring
    _ = |F/(6*V)+d/4*t|/t := by rw [abs_div,abs_of_pos tp]
    _ ≤ (C+d*t/V)/t := h
    _ = C/t+d/V := by field_simp [Vp.ne',tp.ne']

private theorem lower_secant (G : Gauge) (n : Side) (p : Face (Per n)) {β γ : ℝ} (order : β<γ) :
    Real.log (partition G n β)/(6*(n.val:ℝ)^4) -
        Real.log (partition G n γ)/(6*(n.val:ℝ)^4) ≤
      (γ-β)*(∫ U, G.price (faceValue U p) ∂law G n β) := by
  let F := fun b => Real.log (partition G n b)
  let D := fun b => -(∫ U, energy U ∂law G n b)
  have derivative (b : ℝ) : HasDerivAt F (D b) b := (wilson_energy_response G n b).1
  obtain ⟨t,ht,secant⟩ := exists_hasDerivAt_eq_slope F D order
    (continuous_iff_continuousAt.mpr (fun b => (derivative b).continuousAt)).continuousOn
    (fun b _ => derivative b)
  have den := sub_pos.mpr order
  have eqn := (eq_div_iff den.ne').mp secant
  have mean := wilson_mean_energy_antitone G n ht.1.le
  have v : 0<(n.val:ℝ)^4 := pow_pos (by exact_mod_cast n.property) _
  dsimp only [F,D] at eqn
  rw [wilson_mean_single_face,← sub_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [eqn,mul_le_mul_of_nonneg_left mean den.le]

/-- All weak-coupling paths with log-coupling subextensive have a common
    strictly positive lower bound on the coupling-scaled single-face mean. -/
theorem wilson_rescaled_plaquette_lower {G : Gauge} (hG : G.Simple) :
    ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ → Side) (β : ℕ → ℝ),
      Tendsto (fun q => (n q).val) atTop atTop → Tendsto β atTop atTop →
      Tendsto (fun q => Real.log (β q)/((n q).val:ℝ)^4) atTop (𝓝 0) →
      ∀ p : ∀ q, Face (Per (n q)), ∀ᶠ q in atTop,
        c ≤ β q*(∫ U, G.price (faceValue U (p q)) ∂law G (n q) (β q)) := by
  obtain ⟨C,hC,bound⟩ := wilson_free_energy_bound G
  haveI := hG.nontrivial_color
  have hdN : 0<G.lieDim := by rw [Gauge.lieDim,← G.colorIso.finrank_eq]; exact Module.finrank_pos
  let d := (G.lieDim:ℝ)
  have hd : 0<d := by dsimp only [d]; exact_mod_cast hdN
  let T := Real.exp (4*(2*C+2)/d)
  have T1 : 1<T := Real.one_lt_exp_iff.mpr (by positivity)
  have Tp : 0<T := zero_lt_one.trans T1
  have paid : d/4*Real.log T=2*C+2 := by
    rw [show Real.log T=4*(2*C+2)/d from Real.log_exp _]
    field_simp [hd.ne']
  refine ⟨(T-1)⁻¹,inv_pos.mpr (sub_pos.mpr T1),?_⟩
  intro n β size bare ratio p
  let V := fun q => ((n q).val:ℝ)^4
  have vol : Tendsto V atTop atTop :=
    (tendsto_pow_atTop (n:=4) (by decide)).comp (tendsto_natCast_atTop_atTop.comp size)
  have joint : Tendsto (fun q => d*Real.log (β q)/V q+d*Real.log (T*β q)/V q)
      atTop (𝓝 0) := by
    have h := ((ratio.const_mul d).add (vol.const_div_atTop (d*Real.log T))).add (ratio.const_mul d)
    rw [mul_zero,zero_add,add_zero] at h
    apply h.congr'
    filter_upwards [bare.eventually_gt_atTop 0] with q pos
    rw [Real.log_mul Tp.ne' pos.ne']
    dsimp only [V]; ring
  filter_upwards [size.eventually_ge_atTop 2,bare.eventually_ge_atTop 1,
    joint.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with q hn hb small
  have pos := zero_lt_one.trans_le hb
  have ord : β q < T*β q := lt_mul_of_one_lt_left pos T1
  have hi := (abs_le.mp (bound (n q) hn (T*β q) (hb.trans ord.le))).2
  have lo := (abs_le.mp (bound (n q) hn (β q) hb)).1
  change d*Real.log (β q)/V q+d*Real.log (T*β q)/V q<1 at small
  change -(C+d*Real.log (β q)/V q) ≤ _+d/4*Real.log (β q) at lo
  change _+d/4*Real.log (T*β q) ≤ C+d*Real.log (T*β q)/V q at hi
  rw [Real.log_mul Tp.ne' pos.ne'] at hi small
  have slope := lower_secant G (n q) (p q) ord
  rw [inv_eq_one_div,div_le_iff₀ (sub_pos.mpr T1)]
  nlinarith only [hi,lo,small,paid,slope]

end OctoberRecovery
#print axioms OctoberRecovery.wilson_free_energy_leading
#print axioms OctoberRecovery.wilson_rescaled_plaquette_lower
