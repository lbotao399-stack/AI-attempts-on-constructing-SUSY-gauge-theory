-- SPDX-License-Identifier: Apache-2.0
import OctoberPlaquettePressure

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson YM.Push.Corrected MeasureTheory Set
open scoped Topology

/-- The finite pressure per positive plaquette has a bounded error and a
    four-rim correction relative to the Lie-dimension logarithm. -/
theorem wilson_free_energy_bound (G : Gauge) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : Side), 2≤n.val → ∀ β : ℝ, 1≤β →
      |Real.log (partition G n β)/(6*(n.val:ℝ)^4)+(G.lieDim:ℝ)/4*Real.log β|
        ≤ C + (G.lieDim:ℝ)*Real.log β/(n.val:ℝ)^4 := by
  obtain ⟨a,_,ha,ha1,_,lower,_⟩ := Next.Rank.integral_budget G
  obtain ⟨_,b,_,hb,upper⟩ := Next.Rank.shell_volume G
  let B := max 1 b
  let M := multiplier G (1/4)
  have B1 : 1≤B := le_max_left ..
  have Bp : 0<B := zero_lt_one.trans_le B1
  have M1 : 1≤M := mult_ge G _
  have Mp : 0<M := zero_lt_one.trans_le M1
  have logsA := Real.log_nonpos ha.le ha1
  have logsB := Real.log_nonneg B1
  have logsM := Real.log_nonneg M1
  let C := 2 - Real.log a + Real.log B + Real.log M
  have Cpos : 0<C := by dsimp [C]; linarith
  refine ⟨C,Cpos,?_⟩
  intro n hn β hb1
  let r := (Real.sqrt β)⁻¹
  have bp : 0<β := zero_lt_one.trans_le hb1
  have rp : 0<r := inv_pos.mpr (Real.sqrt_pos.mpr bp)
  have small : r≤1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb1)
  have scale : β*r^2=1 := by
    rw [show r^2=β⁻¹ by simp [r,inv_pow,Real.sq_sqrt bp.le],mul_inv_cancel₀ bp.ne']
  let H := G.probHaar.real (G.shell (r/4))
  have lo : a*r^G.lieDim≤H := lower r rp small
  have Hpos : 0<H := (mul_pos ha (pow_pos rp _)).trans_le lo
  have hi : H≤ B*r^G.lieDim := by
    apply ((upper (r/4) (by positivity)).2).trans
    exact mul_le_mul (le_max_right ..) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) Bp.le
  have lowH := Real.log_le_log (mul_pos ha (pow_pos rp _)) lo
  have highH := Real.log_le_log Hpos hi
  have logr : Real.log r = -(Real.log β/2) := by simp [r,Real.log_sqrt bp.le]
  rw [Real.log_mul ha.ne' (pow_pos rp _).ne',Real.log_pow,logr] at lowH
  rw [Real.log_mul Bp.ne' (pow_pos rp _).ne',Real.log_pow,logr] at highH
  let V := (n.val:ℝ)^4
  let J := ((Torus.paid n).card:ℝ)
  have V1 : 1 ≤ V := one_le_pow₀ (by exact_mod_cast n.property : 1 ≤ (n.val:ℝ))
  have Vp := zero_lt_one.trans_le V1
  have J0 : 0≤J := Nat.cast_nonneg _
  have count : J+4=3*V+1 := by
    have h := (Torus.rim_count hn).trans (Torus.howmany hn)
    rw [site_card] at h; dsimp only [J,V]; exact_mod_cast h
  have Jle : J≤3*V := by linarith
  have J4 : J+4≤4*V := by linarith
  have floor := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos Hpos _))
    (wilson_partition_shell_lower (G:=G) hn bp rp scale)
  change Real.log (Real.exp (-3*V)* H^(Torus.free n).card) ≤ _ at floor
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos Hpos _).ne',Real.log_exp,Real.log_pow,
    ← Torus.rim_count hn,Nat.cast_add,Nat.cast_ofNat] at floor
  change -3*V+(J+4)*Real.log H ≤ _ at floor
  have monotone : partition G n β ≤ partition G n (β/2) :=
    integral_mono (bare_integrable _) (bare_integrable _) (fun U =>
      Real.exp_monotone (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg U)))
  have ceil := Real.log_le_log (partition_pos β) (monotone.trans
    (wilson_half_partition_shell_upper (G:=G) hn bp rp scale))
  change _ ≤ Real.log ((Real.exp 1 * M * H)^(Torus.paid n).card) at ceil
  rw [Real.log_pow,Real.log_mul (mul_pos (Real.exp_pos _) Mp).ne' Hpos.ne',
    Real.log_mul (Real.exp_pos _).ne' Mp.ne',Real.log_exp] at ceil
  change _ ≤ J*(1+Real.log M+Real.log H) at ceil
  let d := (G.lieDim:ℝ)*Real.log β
  have d0 : 0≤d := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hb1)
  have loComp : -3*V+(J+4)*(Real.log a-d/2) ≤ Real.log (partition G n β) := by
    apply le_trans ?_ floor
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (by dsimp [d]; linarith only [lowH]) (by linarith)
  have hiComp : Real.log (partition G n β) ≤ J*(1+Real.log M+Real.log B-d/2) := by
    apply ceil.trans
    exact mul_le_mul_of_nonneg_left (by dsimp [d]; linarith only [highH]) J0
  have lowCount := mul_le_mul_of_nonpos_right J4 logsA
  have highCount := mul_le_mul_of_nonneg_right Jle
    (by linarith : 0≤1+Real.log M+Real.log B)
  have identity := congrArg (fun x => x*d) count
  have constLow : (3-4*Real.log a)*V ≤ 6*C*V := by
    apply mul_le_mul_of_nonneg_right _ Vp.le
    dsimp only [C]; linarith
  have constHigh : 3*V*(1+Real.log M+Real.log B) ≤ 6*C*V := by
    rw [show 3*V*(1+Real.log M+Real.log B)=3*(1+Real.log M+Real.log B)*V by ring]
    apply mul_le_mul_of_nonneg_right _ Vp.le
    dsimp only [C]; linarith
  change |Real.log (partition G n β)/(6*V)+(G.lieDim:ℝ)/4*Real.log β| ≤ C+d/V
  rw [show (G.lieDim:ℝ)/4*Real.log β=d/4 by dsimp only [d]; ring,abs_le]
  constructor <;> field_simp [Vp.ne'] <;>
    nlinarith only [loComp,hiComp,lowCount,highCount,identity,constLow,constHigh,d0]

end OctoberRecovery
#print axioms OctoberRecovery.wilson_free_energy_bound
