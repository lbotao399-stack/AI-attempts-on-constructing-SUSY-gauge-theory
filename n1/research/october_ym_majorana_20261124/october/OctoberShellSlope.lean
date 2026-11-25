-- SPDX-License-Identifier: Apache-2.0
import OctoberMomentumShell

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Stationary MeasureTheory Filter
open scoped Topology

/-- Uniform estimate per logarithmic width, including arbitrarily thin shells. -/
theorem wilson_shell_slope {G : Gauge} (hG : G.Simple) {V : Jar G}
    {η C ε : ℝ} (fees : V.fees η C) (grey : V.grey) (he : 0 < ε) (hη : 0 < η) (D A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : Orion V η D ε A) (r R : ℝ),
      p.μ ≤ r → r < R → R ≤ 1 →
      let F := keelRay (amena p.μ G (p.l.combine V).cast) p.a
      |cartWeight * (∫ x in orbShell r \ orbShell R, (F (exileE x)).re) /
        Real.log (R/r) + G.slopeConstant| ≤ B/(8*Real.pi^2)*(R+(p.μ/r)^2) := by
  obtain ⟨B,hB,bill⟩ := wilson_shell_error hG fees grey he hη D A
  refine ⟨B,hB,fun p r R hμ hrR hR => ?_⟩
  let L := Real.log (R/r)
  have hr := p.rate.amount.1.trans_le hμ
  have hp := hr.trans hrR
  have ratio := div_pos hp hr
  have large : 1 < R/r := (one_lt_div hr).2 hrR
  have hL : 0 < L := Real.log_pos large
  have radius : R-r ≤ R*L := by
    have cut := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ratio) hp.le
    calc
      R-r = R*(1-(R/r)⁻¹) := by field_simp [hp.ne',hr.ne']
      _ ≤ R*L := cut
  have mass : r⁻¹^2 - R⁻¹^2 ≤ r⁻¹^2*(2*L) := by
    have cut := Real.one_sub_inv_le_log_of_pos (pow_pos ratio 2)
    rw [Real.log_pow] at cut
    calc
      r⁻¹^2-R⁻¹^2 = r⁻¹^2*(1-((R/r)^2)⁻¹) := by field_simp [hr.ne',hp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left cut (sq_nonneg _)
  let Q := cartWeight * (∫ x in orbShell r \ orbShell R,
    (keelRay (amena p.μ G (p.l.combine V).cast) p.a (exileE x)).re)
  change |Q / L + G.slopeConstant| ≤ _
  rw [div_add' Q G.slopeConstant L hL.ne', abs_div,abs_of_pos hL,div_le_iff₀ hL]
  have shell := bill p r R hμ hrR.le hR
  change |Q+G.slopeConstant*L| ≤ _ at shell
  calc
    _ ≤ _ := shell
    _ ≤ cartWeight*B*(2*Real.pi^2*(R*L)+Real.pi^2*p.μ^2*(r⁻¹^2*(2*L))) := by
      have nonneg := mul_nonneg cart_weight_pos.le hB
      gcongr
    _ = _ := by unfold cartWeight; field_simp [Real.pi_ne_zero,hr.ne']; ring

/-- All original lattice data may vary. Only scale separation and a common
    stationary comparison are required. The width can vanish arbitrarily fast. -/
theorem wilson_shell_limit {G : Gauge} (hG : G.Simple) {V : Jar G}
    {η C ε : ℝ} (fees : V.fees η C) (grey : V.grey) (he : 0 < ε) (hη : 0 < η) (D A : ℝ)
    (p : ℕ → Orion V η D ε A) (r R : ℕ → ℝ)
    (inside : ∀ᶠ n in atTop, (p n).μ ≤ r n ∧ r n < R n ∧ R n ≤ 1)
    (shrinks : Tendsto R atTop (𝓝 0))
    (separation : Tendsto (fun n => (p n).μ / r n) atTop (𝓝 0)) :
    Tendsto (fun n => cartWeight * (∫ x in orbShell (r n) \ orbShell (R n),
      (keelRay (amena (p n).μ G ((p n).l.combine V).cast) (p n).a (exileE x)).re) /
        Real.log (R n / r n)) atTop (𝓝 (-G.slopeConstant)) := by
  obtain ⟨B,_,bill⟩ := wilson_shell_slope hG fees grey he hη D A
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g:=fun n => B/(8*Real.pi^2)*(R n+((p n).μ/r n)^2)) (Eventually.of_forall fun _ => dist_nonneg)
  · filter_upwards [inside] with n hn
    rw [Real.dist_eq, sub_neg_eq_add]
    exact bill _ _ _ hn.1 hn.2.1 hn.2.2
  · simpa using (shrinks.add (separation.pow 2)).const_mul (B/(8*Real.pi^2))

end OctoberRecovery.Stationary

#print axioms OctoberRecovery.Stationary.wilson_shell_slope
#print axioms OctoberRecovery.Stationary.wilson_shell_limit
