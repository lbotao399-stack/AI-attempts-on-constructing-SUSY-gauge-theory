import ActualOrdinaryEllCoverGeomCore432
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Same original full physical integer displacement shell.
Two polynomial moments paid by spare exponential; no finite
period factor or independently summed fine residue. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryCoverLengthAdd432(d c:LiftVector):
    actualOrdinaryEllCoverLength432 (d+c)≤actualOrdinaryEllCoverLength432 d+
      actualOrdinaryEllCoverLength432 c:=by
  unfold actualOrdinaryEllCoverLength432
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=>Int.natAbs_add_le (d i) (c i))

theorem actualOldOrdinaryEndShellMoment432(σ:ℝ)(hσ:0<σ):
    Summable (fun d:LiftVector=>(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*
      Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ))) :=by
  let K:ℝ:=(1+4/σ)^2
  have hK:0≤K:=by dsimp [K];positivity
  have hgeom:Summable (fun d:LiftVector=>Real.exp (-(σ/2)*(actualOrdinaryEllCoverLength432 d:ℝ))):=by
    convert actualOrdinaryEllCoverGeomSummable432 (Real.exp (-(σ/2))) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith)) using 1
    funext d;rw [←Real.exp_nat_mul];congr 1;ring
  apply Summable.of_nonneg_of_le (fun _=>by positivity) _ (hgeom.mul_left K)
  intro d
  let t:ℝ:=actualOrdinaryEllCoverLength432 d
  have ht:0≤t:=by dsimp [t];positivity
  have he:1≤Real.exp ((σ/4)*t):=Real.one_le_exp (by positivity)
  have hte:t≤(4/σ)*Real.exp ((σ/4)*t):=by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hσ).mpr
    have h:=Real.add_one_le_exp ((σ/4)*t)
    nlinarith
  have h1:1+t≤(1+4/σ)*Real.exp ((σ/4)*t):=by
    rw [add_mul,one_mul];exact add_le_add he hte
  change (1+t)^2*Real.exp (-σ*t)≤K*Real.exp (-(σ/2)*t)
  calc
    _≤((1+4/σ)*Real.exp ((σ/4)*t))^2*Real.exp (-σ*t):=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) (Real.exp_pos _).le
    _=_:=by dsimp [K];rw [mul_pow,←Real.exp_nat_mul,mul_assoc,←Real.exp_add];congr 2;ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryCoverLengthAdd432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryEndShellMoment432
