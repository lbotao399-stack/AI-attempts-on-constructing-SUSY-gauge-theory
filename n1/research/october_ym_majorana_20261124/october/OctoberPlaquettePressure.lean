-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonFaceResponse
import YM.Push.CORRECTED_COLUMNS.Integrals
import YM.Push.CORRECTED_COLUMNS.Haar
import YM.Next.RANK.Haar

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson YM.Push.Corrected MeasureTheory Finset Set
open scoped Topology

private theorem pressure_secant (G : Gauge) (n : Side) {β : ℝ} (hb : 0 < β) :
    β/2 * (∫ U, energy U ∂law G n β) ≤
      Real.log (partition G n (β/2)) - Real.log (partition G n β) := by
  let F := fun b => Real.log (partition G n b)
  let D := fun b => -(∫ U, energy U ∂law G n b)
  have derivative (b : ℝ) : HasDerivAt F (D b) b := (wilson_energy_response G n b).1
  obtain ⟨c,hc,secant⟩ := exists_hasDerivAt_eq_slope F D (half_lt_self hb)
    (continuous_iff_continuousAt.mpr (fun b => (derivative b).continuousAt)).continuousOn
    (fun b _ => derivative b)
  have den : 0 < β-β/2 := by linarith
  have eqn := (eq_div_iff den.ne').mp secant
  have order := wilson_mean_energy_antitone G n hc.2.le
  dsimp only [D,F] at eqn
  nlinarith only [eqn,mul_le_mul_of_nonneg_left order (half_pos hb).le]

/-- Gauge-fixing on a spanning tree leaves exactly three edges per site plus one. -/
theorem wilson_partition_shell_lower {G : Gauge} {n : Side} (hn : 2 ≤ n.val)
    {β r : ℝ} (hb : 0 < β) (hr : 0 < r) (scale : β*r^2=1) :
    Real.exp (-3*(n.val:ℝ)^4) * G.probHaar.real (G.shell (r/4))^(Torus.free n).card
      ≤ partition G n β := by
  apply Torus.denominator hn (bare β) (bare_integrable _) (fun t U => bare_gauge _ _ _)
    (fun U => (bare_pos _ U).le) r hr
  intro U shelter
  apply Real.exp_monotone
  have sizes (p : Face (Per n)) : G.price (faceValue U p) ≤ r^2/2 := by
    have sq := pow_le_pow_left₀ (G.chord_nonneg _) (RG.faceBound shelter p) 2
    rw [G.chord_price] at sq; linarith
  have sum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => sizes p)
  change energy U ≤ _ at sum
  simp only [sum_const,card_univ,nsmul_eq_mul] at sum
  have count : Fintype.card (Face (Per n)) = 6*n.val^4 := by
    rw [Fintype.card_prod,show Fintype.card PlaqAxes=6 by decide]
    simp [Four,Per,Axis,mul_comm]
  rw [count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at sum
  nlinarith only [mul_le_mul_of_nonneg_left sum hb.le,congrArg (fun z => (n.val:ℝ)^4*z) scale]

/-- Upper partition estimate from elimination over the non-tree, non-rim edges. -/
theorem wilson_half_partition_shell_upper {G : Gauge} {n : Side} (hn : 2 ≤ n.val)
    {β r : ℝ} (hb : 0 < β) (hr : 0 < r) (scale : β*r^2=1) :
    partition G n (β/2) ≤
      (Real.exp 1 * multiplier G (1/4) * G.probHaar.real (G.shell (r/4)))^(Torus.paid n).card := by
  let F (u : G.El) := Real.exp (-(β/2)*G.price u)
  have cont : Continuous F := by unfold F; fun_prop
  have hi := cont.integrable_of_hasCompactSupport (μ:=G.probHaar) (HasCompactSupport.of_compactSpace _)
  have cap : (∫ u, F u ∂G.probHaar) ≤
      Real.exp 1 * multiplier G (1/4) * G.probHaar.real (G.shell (r/4)) := by
    have point (u : G.El) : F u ≤ Real.exp 1 * link G (1/4) (r/4) u := by
      unfold F link
      rw [← Real.exp_add,Real.exp_le_exp]
      have price := G.chord_price u
      rw [(eq_div_iff (pow_ne_zero 2 hr.ne')).mpr scale]
      field_simp [hr.ne']
      nlinarith only [sq_nonneg (G.chord u-2*r),price]
    calc
      _ ≤ ∫ u, Real.exp 1 * link G (1/4) (r/4) u ∂G.probHaar := integral_mono hi
        (((link_cont G _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _) point
      _ ≤ _ := by
        rw [integral_const_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (link_est G _ _ (by norm_num) (by positivity)) (Real.exp_pos _).le
  calc
    _ = ∫ U : Config G n, ∏ p : Face (Per n), F (faceValue U p) ∂prior G n := by
      unfold partition F bare energy; simp_rw [Finset.mul_sum,← Real.exp_sum]
    _ ≤ _ := (Torus.numerator hn F cont (fun _ => (Real.exp_pos _).le) (fun u =>
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (G.price_range u).1))).trans
        (pow_le_pow_left₀ (integral_nonneg (fun _ => (Real.exp_pos _).le)) cap _)

/-- Matched numerator/denominator tree counts leave precisely four powers
    of the small Haar ball in this finite physical observable. -/
theorem wilson_plaquette_pressure (G : Gauge) :
    ∃ a : ℝ, 0<a ∧ a≤1 ∧ ∀ (n : Side), 2≤n.val → ∀ β : ℝ, 1≤β → ∀ p : Face (Per n),
      β * (∫ U, G.price (faceValue U p) ∂law G n β) ≤
        2+Real.log (multiplier G (1/4)) +
        (-4*Real.log a+2*(G.lieDim:ℝ)*Real.log β)/(3*(n.val:ℝ)^4) := by
  obtain ⟨a,_,ha,ha1,_,lower,_⟩ := Next.Rank.integral_budget G
  refine ⟨a,ha,ha1,?_⟩
  intro n hn β hb p
  let r := (Real.sqrt β)⁻¹
  have bp : 0<β := lt_of_lt_of_le zero_lt_one hb
  have rp : 0<r := inv_pos.mpr (Real.sqrt_pos.mpr bp)
  have small : r≤1 := inv_le_one_of_one_le₀ ((Real.one_le_sqrt).mpr hb)
  have scale : β*r^2=1 := by rw [show r^2=(β)⁻¹ by simp [r,inv_pow,Real.sq_sqrt bp.le]]; exact mul_inv_cancel₀ bp.ne'
  let H := G.probHaar.real (G.shell (r/4))
  let M := multiplier G (1/4)
  let J := (Torus.paid n).card
  have hh : a*r^G.lieDim ≤ H := lower r rp small
  have Hpos : 0<H := (mul_pos ha (pow_pos rp _)).trans_le hh
  have Mpos : 0<M := zero_lt_one.trans_le (mult_ge G _)
  have floor := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos Hpos _)) (wilson_partition_shell_lower hn bp rp scale)
  have ceil := Real.log_le_log (partition_pos (β/2)) (wilson_half_partition_shell_upper (G:=G) hn bp rp scale)
  change Real.log (Real.exp (-3*(n.val:ℝ)^4)* H^(Torus.free n).card) ≤ _ at floor
  change _ ≤ Real.log ((Real.exp 1 * M * H)^J) at ceil
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos Hpos _).ne',Real.log_exp,Real.log_pow,
    ← Torus.rim_count hn,Nat.cast_add,Nat.cast_ofNat] at floor
  rw [Real.log_pow,Real.log_mul (mul_pos (Real.exp_pos _) Mpos).ne' Hpos.ne',
    Real.log_mul (Real.exp_pos _).ne' Mpos.ne',Real.log_exp] at ceil
  have mass := Real.log_le_log (mul_pos ha (pow_pos rp _)) hh
  rw [Real.log_mul ha.ne' (pow_pos rp _).ne',Real.log_pow,show Real.log r= -(Real.log β/2) by
    simp only [r,Real.log_inv,Real.log_sqrt bp.le]] at mass
  have scaleCount : (J:ℝ)+4=3*(n.val:ℝ)^4+1 := by
    have e := (Torus.rim_count hn).trans (Torus.howmany hn)
    rw [site_card] at e; exact_mod_cast e
  have vp : 0<(n.val:ℝ)^4 := pow_pos (by exact_mod_cast n.property) _
  have multNonneg : 0≤Real.log M := Real.log_nonneg (mult_ge G _)
  have count : (J:ℝ) ≤ 3*(n.val:ℝ)^4 := by linarith
  have secant := pressure_secant G n bp
  rw [wilson_mean_single_face]
  change β * _ ≤ 2+Real.log M+_
  field_simp [vp.ne']
  change -3*(n.val:ℝ)^4+((J:ℝ)+4)*Real.log H ≤ _ at floor
  nlinarith only [floor,ceil,secant,mass,mul_le_mul_of_nonneg_right count (by linarith : 0≤1+Real.log M)]

end OctoberRecovery
#print axioms OctoberRecovery.wilson_partition_shell_lower
#print axioms OctoberRecovery.wilson_half_partition_shell_upper
#print axioms OctoberRecovery.wilson_plaquette_pressure
