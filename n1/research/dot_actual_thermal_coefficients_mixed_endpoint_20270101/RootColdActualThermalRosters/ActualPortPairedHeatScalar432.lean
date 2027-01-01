import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
/-! Exact finite scalar of an actual paired eigenvalue roster.
For Tr H = 2∑lam=0, ∏(1+e^{2slam})=2^{#pairs}e^{∑log cosh(slam)}.
The paired spectral registration itself is separate. -/
namespace Paper
noncomputable section
open Finset

theorem actualPortHeatPairScalarOne432(x:ℝ):
    1+Real.exp (2*x)=2*Real.exp x*Real.cosh x:=by
  have he:Real.exp x*Real.exp x=Real.exp (2*x):=by rw [←Real.exp_add];congr 1;ring
  have hn:Real.exp x*Real.exp (-x)=1:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [Real.cosh_eq]
  calc
    _=Real.exp x*Real.exp x+Real.exp x*Real.exp (-x):=by rw [he,hn,add_comm]
    _ = _ :=by ring

theorem actualPortPairedHeatScalar432 {ι:Type*}[Fintype ι](s:ℝ)(lam:ι→ℝ):
    (Finset.univ : Finset ι).prod (fun i : ι=>1+Real.exp (2*(s*lam i)))=
      2^(Fintype.card ι)*Real.exp (s*(Finset.univ.sum lam)+
        (Finset.univ : Finset ι).sum (fun i : ι=>Real.log (Real.cosh (s*lam i)))):=by
  calc
    _=(Finset.univ : Finset ι).prod (fun i:ι=>2*Real.exp (s*lam i)*Real.exp (Real.log (Real.cosh (s*lam i)))):=by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Real.exp_log (Real.cosh_pos _),actualPortHeatPairScalarOne432]
    _ = _ :=by
      rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        ←Real.exp_sum,←Real.exp_sum,Real.exp_add,Finset.mul_sum]
      ring

theorem actualPortPairedHeatTraceZeroScalar432 {ι:Type*}[Fintype ι](s:ℝ)(lam:ι→ℝ)
    (ht:Finset.univ.sum lam=0):
    (Finset.univ : Finset ι).prod (fun i:ι=>1+Real.exp (2*(s*lam i)))=
      2^(Fintype.card ι)*Real.exp ((Finset.univ : Finset ι).sum (fun i:ι=>Real.log (Real.cosh (s*lam i)))):=by
  rw [actualPortPairedHeatScalar432,ht,mul_zero,zero_add]

end
end Paper
#print axioms Paper.actualPortHeatPairScalarOne432
#print axioms Paper.actualPortPairedHeatScalar432
#print axioms Paper.actualPortPairedHeatTraceZeroScalar432
