import ActualOldNativeLiteralStationaryStageEnvelope432
namespace Step17Source.Occupied.Marked
open Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- The literal original radius r=ceil(log(x)^2) in the same stationary
parameter s=log y, not an independent polynomial curve. It diverges,
while r≤2s² and (s−1)²≤r eventually. -/
theorem actualOldNativeLiteralStationaryRadiusCurve432(L:ℕ)(hL:1≤L):
    let ell:=11*Real.log (L:ℝ)/(3*Real.pi^2)
    let r:=fun s:ℝ=>actualOldNativeLiteralStationaryRadius432 (Real.exp s-ell)
    (∀ᶠ s in atTop,1≤r s∧(s-1)^2≤r s∧r s≤2*s^2) ∧ Tendsto r atTop atTop:=by
  intro ell r
  have hLr:1≤(L:ℝ):=by exact_mod_cast hL
  have he:0≤ell:=by have h:=Real.log_nonneg hLr;unfold ell;positivity
  let A:=max (2*ell) 1
  have hA:0<A:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbounds:∀ᶠ s:ℝ in atTop,1≤r s∧(s-1)^2≤r s∧r s≤2*s^2:=by
    filter_upwards [eventually_ge_atTop (Real.log A),eventually_ge_atTop (2:ℝ)] with s hs hs2
    have hAexp:A≤Real.exp s:=by simpa only [Real.exp_log hA] using Real.exp_le_exp.mpr hs
    have h2ell:2*ell≤Real.exp s:=(show 2*ell≤A from le_max_left _ _).trans hAexp
    let x:=Real.exp s-ell
    have hx:Real.exp s/2≤x:=by unfold x;linarith
    have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
    have hxe:x≤Real.exp s:=by unfold x;linarith
    have hlo:=Real.strictMonoOn_log.monotoneOn (by positivity:0<Real.exp s/2) hx0 hx
    have hhi:=Real.strictMonoOn_log.monotoneOn hx0 (Real.exp_pos s) hxe
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at hlo
    rw [Real.log_exp] at hhi
    have hlog2:Real.log 2≤1:=by have h:=Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ));norm_num at h ⊢;exact h
    have hl:s-1≤Real.log x:=by linarith
    have hlogx:0≤Real.log x:=by linarith
    have hlow:(s-1)^2≤(Real.log x)^2:=by nlinarith [mul_nonneg (show 0≤Real.log x-(s-1) by linarith) (show 0≤Real.log x+(s-1) by linarith)]
    have hhigh:(Real.log x)^2≤s^2:=by nlinarith [mul_nonneg (show 0≤s-Real.log x by linarith) (show 0≤s+Real.log x by linarith)]
    have hrlo:(Real.log x)^2≤r s:=Nat.le_ceil _
    have hrhi:r s<(Real.log x)^2+1:=Nat.ceil_lt_add_one (sq_nonneg _)
    refine ⟨?_,hlow.trans hrlo,?_⟩
    · nlinarith [hlow.trans hrlo,sq_nonneg (s-2)]
    · nlinarith [hhigh,hrhi,sq_nonneg (s-2)]
  refine ⟨hbounds,tendsto_atTop.2 (fun b=>?_)⟩
  filter_upwards [hbounds,eventually_ge_atTop (max b 0+2)] with s hs hb
  have hsb:b≤s-1:=by linarith [le_max_left b (0:ℝ)]
  have hs1:1≤s-1:=by linarith [le_max_right b (0:ℝ)]
  exact hsb.trans ((by nlinarith [mul_nonneg (show 0≤s-1 by linarith) (show 0≤s-2 by linarith)]:s-1≤(s-1)^2).trans hs.2.1)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryRadiusCurve432
