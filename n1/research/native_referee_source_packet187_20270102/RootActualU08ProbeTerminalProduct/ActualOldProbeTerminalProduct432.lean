import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
noncomputable section
namespace B7ActualOldOriginalObsGauge
open scoped BigOperators
/-- A conditional receiver for the *complete* original charged orientation
product, as in Running (7). No per-step estimate on each charged row. -/
theorem actualOldProbeTerminalProduct432 (s n:ℕ)(lam beta:ℕ→ℝ)
    (L aN ase Kraw Kanch Kori Kterm E D Psum:ℝ)
    (hL:0≤L)(ha:0≤aN)(hraw:0≤Kraw)(hanch:0≤Kanch)(hori:0≤Kori)(hterm:0≤Kterm)
    (hlam:∀j<n,0<lam (s+j))(hbs:0<beta s)(hbn:0<beta (s+n))
    (hlog:(∑j∈Finset.range n,Real.log (lam (s+j)))≤Real.log (beta (s+n)/beta s)+E)
    (hspacing:aN*L^n=ase)
    (hColumn:D≤Kanch*Kraw*Kori*L^n*(∏j∈Finset.range n,lam (s+j)))
    (hTerminal:Psum≤Kterm*D):
    aN*Psum≤(Kterm*Kanch*Kraw*Kori*ase*Real.exp E/beta s)*beta (s+n):=by
  have hpos (j:ℕ):j∈Finset.range n→0<lam (s+j):=fun hj=>hlam j (Finset.mem_range.mp hj)
  have hprod:0<(∏j∈Finset.range n,lam (s+j)):=Finset.prod_pos (fun j hj=>hpos j hj)
  have hratio:0<beta (s+n)/beta s:=div_pos hbn hbs
  have hprodle:(∏j∈Finset.range n,lam (s+j))≤Real.exp E*(beta (s+n)/beta s):=by
    rw [←Real.log_prod (fun j hj=>(hpos j hj).ne')] at hlog
    have hh:=Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hprod,Real.exp_add,Real.exp_log hratio] at hh
    simpa [mul_comm] using hh
  have has:0≤ase:=by rw [←hspacing];positivity
  calc
    _≤aN*(Kterm*D):=mul_le_mul_of_nonneg_left hTerminal ha
    _≤aN*(Kterm*(Kanch*Kraw*Kori*L^n*(∏j∈Finset.range n,lam (s+j)))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hColumn hterm) ha
    _=Kterm*Kanch*Kraw*Kori*ase*(∏j∈Finset.range n,lam (s+j)):=by rw [←hspacing];ring
    _≤(Kterm*Kanch*Kraw*Kori*ase)*(Real.exp E*(beta (s+n)/beta s)):=mul_le_mul_of_nonneg_left hprodle (by positivity)
    _=_:=by ring
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actualOldProbeTerminalProduct432
