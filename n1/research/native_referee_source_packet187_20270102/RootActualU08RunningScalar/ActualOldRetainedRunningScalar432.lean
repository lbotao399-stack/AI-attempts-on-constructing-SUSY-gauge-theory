import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace B7ActualOldOriginalObsGauge
open scoped BigOperators

/-- Receipt for the actual original scalar orientation amplitude. The
single global accumulated log error is an explicit original input. -/
theorem actualOldRetainedRunningScalar432 (s n:ℕ)(lam beta A:ℕ→ℝ)
    (L aN ase Kraw Kanch E D:ℝ)
    (hL:0≤L)(ha:0≤aN)(hraw:0≤Kraw)(hanch:0≤Kanch)
    (hlam:∀j<n,0<lam (s+j))(hbs:0<beta s)(hbn:0<beta (s+n))
    (hA:∀j≤n,0≤A (s+j))(hEnd:A (s+n)≤Kraw)
    (hstep:∀j<n,A (s+j)≤L*lam (s+j)*A (s+j+1))
    (hlog:(∑j∈Finset.range n,Real.log (lam (s+j)))≤Real.log (beta (s+n)/beta s)+E)
    (hspacing:aN*L^n=ase)(hD:D≤Kanch*A s):
    aN*D≤Kanch*Kraw*ase*Real.exp E*(beta (s+n)/beta s):=by
  have hpos (k:ℕ):k ∈ Finset.range n → 0<lam (s+k) := fun hk=>hlam k (Finset.mem_range.mp hk)
  have hprod:0<(∏j∈Finset.range n,lam (s+j)):=Finset.prod_pos (fun j hj=>hpos j hj)
  have hratio:0<beta (s+n)/beta s:=div_pos hbn hbs
  have hprodle:(∏j∈Finset.range n,lam (s+j))≤Real.exp E*(beta (s+n)/beta s):=by
    rw [←Real.log_prod (fun j hj=>(hpos j hj).ne')] at hlog
    have hh:=Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hprod,Real.exp_add,Real.exp_log hratio] at hh
    simpa [mul_comm] using hh
  have hchain:∀r≤n,A s≤L^r*(∏j∈Finset.range r,lam (s+j))*A (s+r):=by
    intro r
    induction r with
    | zero=>intro _;simp
    | succ r ih=>
      intro hr
      have hr':r≤n:=by omega
      have hcoef:0≤L^r*(∏j∈Finset.range r,lam (s+j)):=by
        exact mul_nonneg (pow_nonneg hL _) (Finset.prod_nonneg (fun j hj=>(hlam j (by have:=Finset.mem_range.mp hj;omega)).le))
      calc
        _≤L^r*(∏j∈Finset.range r,lam (s+j))*A (s+r):=ih hr'
        _≤L^r*(∏j∈Finset.range r,lam (s+j))*(L*lam (s+r)*A (s+r+1)):=mul_le_mul_of_nonneg_left (hstep r (by omega)) hcoef
        _=_:=by rw [pow_succ,Finset.prod_range_succ];ring_nf
  have hcoef:0≤L^n*(∏j∈Finset.range n,lam (s+j)):=mul_nonneg (pow_nonneg hL _) hprod.le
  have has:0≤ase:=by rw [←hspacing];exact mul_nonneg ha (pow_nonneg hL _)
  calc
    _≤aN*(Kanch*A s):=mul_le_mul_of_nonneg_left hD ha
    _≤aN*(Kanch*(L^n*(∏j∈Finset.range n,lam (s+j))*A (s+n))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hchain n le_rfl) hanch) ha
    _≤aN*(Kanch*(L^n*(∏j∈Finset.range n,lam (s+j))*Kraw)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEnd hcoef) hanch) ha
    _=Kanch*Kraw*ase*(∏j∈Finset.range n,lam (s+j)):=by rw [←hspacing];ring
    _≤(Kanch*Kraw*ase)*(Real.exp E*(beta (s+n)/beta s)):=mul_le_mul_of_nonneg_left hprodle (by positivity)
    _=_:=by ring
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedRunningScalar432
