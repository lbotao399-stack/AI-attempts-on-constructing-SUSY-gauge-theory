import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
noncomputable section

/-- Original stationary parameters: y=x+11 log L/(3π²), t=y^(-1/2)
exp((log log y)^2), r=ceil((log x)^2). For fixed chosen positive
selector scale Rsel and fixed block L≥1, the true exponential
selector cutoff is inside L(r−1) for all sufficiently large x.
No arbitrary lower bound on the physical t is assumed. -/
theorem actualOldNativeLiteralSelectorSchedule432 (L Rsel:ℝ)
    (hL:1≤L)(hR:0≤Rsel):
    let ell:=11*Real.log L/(3*Real.pi^2)
    ∃X0:ℝ,∀x:ℝ,X0≤x→
      let y:=x+ell
      let t:=(Real.sqrt y)⁻¹*Real.exp ((Real.log (Real.log y))^2)
      let r:ℝ:=⌈(Real.log x)^2⌉₊
      0<t∧Rsel*Real.log (2/t)≤L*(r-1):=by
  intro ell
  have he:0≤ell:=by have h:=Real.log_nonneg hL; unfold ell; positivity
  let A:=2*(Rsel+1)
  let X0:=Real.exp A+ell+3
  refine ⟨X0,fun x hx=>?_⟩
  intro y t r
  have hA:0≤A:=by unfold A;positivity
  have hxe:Real.exp A≤x:=by unfold X0 at hx;linarith
  have hx2:2≤x:=by unfold X0 at hx;linarith [Real.exp_pos A]
  have hxell:ell≤x:=by unfold X0 at hx;linarith [Real.exp_pos A]
  have hx0:0<x:=by linarith
  have hy:0<y:=by unfold y;linarith
  have hlogx:A≤Real.log x:=by
    rw [←Real.log_exp A]
    exact Real.strictMonoOn_log.monotoneOn (Real.exp_pos A) hx0 hxe
  have hyx:y≤x^2:=by unfold y;nlinarith [hxell,mul_nonneg (show 0≤x by positivity) (show 0≤x-2 by linarith)]
  have hlogy:Real.log y≤2*Real.log x:=by
    have hh:=Real.strictMonoOn_log.monotoneOn hy (by positivity:0<x^2) hyx
    rwa [pow_two,Real.log_mul hx0.ne' hx0.ne',←two_mul] at hh
  have ht:0<t:=by unfold t;positivity
  have hlogt:Real.log t= -Real.log y/2+(Real.log (Real.log y))^2:=by
    unfold t
    rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 hy).ne') (Real.exp_pos _).ne',
      Real.log_inv,Real.log_sqrt hy.le,Real.log_exp]
    ring
  have hlog2:Real.log 2≤1:=by
    have h:=Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ));norm_num at h ⊢;exact h
  have hlog:Real.log (2/t)≤1+Real.log x:=by
    rw [Real.log_div (by norm_num) ht.ne',hlogt]
    linarith [sq_nonneg (Real.log (Real.log y))]
  have hr: (Real.log x)^2≤r:=Nat.le_ceil _
  have hpoly:Rsel*(1+Real.log x)≤(Real.log x)^2-1:=by
    unfold A at hlogx
    have h1:2≤Real.log x:=by linarith
    nlinarith [mul_nonneg (show 0≤Real.log x-Rsel-1 by linarith)
      (show 0≤Real.log x-1 by linarith)]
  have hr1:0≤r-1:=by
    have hh:2≤Real.log x:=by unfold A at hlogx;linarith
    nlinarith [sq_nonneg (Real.log x-2)]
  exact ⟨ht,(mul_le_mul_of_nonneg_left hlog hR).trans
    (hpoly.trans ((sub_le_sub_right hr 1).trans
      (by simpa using mul_le_mul_of_nonneg_right hL hr1)))⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralSelectorSchedule432
