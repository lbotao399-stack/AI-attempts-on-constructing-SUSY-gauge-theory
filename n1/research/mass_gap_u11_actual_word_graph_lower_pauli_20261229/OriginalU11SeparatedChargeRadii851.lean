import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace XuGap.NativeSchwartz
open Filter Topology
/-- The same profile derivative growth on smaller radii is paid by one
larger vacuum tail when radii are exponentially separated. -/
theorem originalU11SeparatedChargeRadii851 {p C K:ℝ}
    (hp:2≤p) (hC:0≤C) (hK:0≤K):
    ∀ᶠ R:ℝ in atTop,
      Real.exp (C*R^(3*p/2)*(Real.log R)^3-(p-1/2)*R^(2*p))≤R^(-K) := by
  let a : ℝ := p/12
  let D : ℝ := C/a^3
  let L : ℝ := K/a
  have ha : 0<a:=by dsimp [a]; linarith
  have hD:0≤D:=by dsimp [D]; positivity
  have hL:0≤L:=by dsimp [L]; positivity
  have h1 : Tendsto (fun R : ℝ=>R^(-p/4)) atTop (𝓝 0) := by
    convert tendsto_rpow_neg_atTop (y:=p/4) (by linarith) using 1
    ring
  have h2 : Tendsto (fun R : ℝ=>R^(a-2*p)) atTop (𝓝 0) := by
    convert tendsto_rpow_neg_atTop (y:=2*p-a) (by dsimp [a];linarith) using 1
    ring
  have hlim : Tendsto (fun R:ℝ=>D*R^(-p/4)+L*R^(a-2*p)) atTop (𝓝 0) := by
    simpa using (h1.const_mul D).add (h2.const_mul L)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    hlim.eventually (gt_mem_nhds (show 0<p-1/2 by linarith))] with R hR hh
  have hr:0<R:=zero_lt_one.trans_le hR
  have hl:Real.log R ≤ R^a/a:=Real.log_le_rpow_div hr.le ha
  have hl0:0≤Real.log R:=Real.log_nonneg hR
  have hcube : C*R^(3*p/2)*(Real.log R)^3≤D*R^(7*p/4) := by
    have z : C*R^(3*p/2)*(Real.log R)^3≤C*R^(3*p/2)*(R^a/a)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 3)
      (mul_nonneg hC (Real.rpow_nonneg hr.le _))
    refine z.trans_eq ?_
    rw [div_pow,←Real.rpow_mul_natCast hr.le]
    dsimp [D,a] at *
    calc
      _=C/(p/12)^3*(R^(3*p/2)*R^((p/12:ℝ)*3)):=by ring
      _=_:=by rw [←Real.rpow_add hr]; congr 2; ring
  have hlog : K*Real.log R≤L*R^a := by
    exact (mul_le_mul_of_nonneg_left hl hK).trans_eq (by dsimp [L]; ring)
  have hm := mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hr (2*p))
  have e1 : (D*R^(-p/4)+L*R^(a-2*p))*R^(2*p)=D*R^(7*p/4)+L*R^a := by
    rw [add_mul,mul_assoc,mul_assoc,←Real.rpow_add hr,←Real.rpow_add hr]
    congr 3 <;> ring
  rw [e1] at hm
  have htotal := (add_le_add hcube hlog).trans hm.le
  rw [show R^(-K)=Real.exp (Real.log R*(-K)) from Real.rpow_def_of_pos hr (-K)]
  apply Real.exp_le_exp.mpr
  nlinarith

#print axioms originalU11SeparatedChargeRadii851
end XuGap.NativeSchwartz
