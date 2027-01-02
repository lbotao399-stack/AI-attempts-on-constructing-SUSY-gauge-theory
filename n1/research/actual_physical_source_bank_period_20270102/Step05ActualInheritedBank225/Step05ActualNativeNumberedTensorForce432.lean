import Step05ActualNativeTensorBridgeGlue432
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Exact numbered derivative of a finite physical tensor polynomial.
All repeated labels contribute once for each original occurrence.
This is the finite algebra in the original cubic force; no symmetry,
distinctness, or hidden multiplicity convention is imposed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R I:Type}[Fintype R][Fintype I][DecidableEq I]
variable {k:ℕ}

def rawTopNativeTensorPolynomial432(T:R→(Fin k→I)→ℝ)(v:I→ℝ):ℝ:=
  ∑r:R,∑q:Fin k→I,T r q*∏t:Fin k,v (q t)

def rawTopNativeTensorForce432(T:R→(Fin k→I)→ℝ)(v:I→ℝ)(i:I):ℝ:=
  ∑r:R,∑q:Fin k→I,∑s:Fin k,if q s=i then T r q*(∏t∈Finset.univ.erase s,v (q t)) else 0

theorem rawTopNativeTensorForceDerivative432(T:R→(Fin k→I)→ℝ)(v:I→ℝ)(i:I):
    HasDerivAt (fun t:ℝ=>rawTopNativeTensorPolynomial432 T (fun e=>v e+t*(if e=i then 1 else 0)))
      (rawTopNativeTensorForce432 T v i) 0:=by
  classical
  unfold rawTopNativeTensorPolynomial432 rawTopNativeTensorForce432
  apply HasDerivAt.fun_sum
  intro r _
  apply HasDerivAt.fun_sum
  intro q _
  have h(t:Fin k):HasDerivAt (fun w:ℝ=>v (q t)+w*(if q t=i then 1 else 0))
      (if q t=i then 1 else 0) 0:=by
    have hc:HasDerivAt (fun _:ℝ=>v (q t)) (0:ℝ) 0:=hasDerivAt_const 0 _
    have hl:HasDerivAt (fun w:ℝ=>w*(if q t=i then 1 else 0)) (if q t=i then 1 else 0) 0:=by
      simpa using (hasDerivAt_id (0:ℝ)).mul_const (if q t=i then (1:ℝ) else 0)
    exact hl.const_add (v (q t))
  have hp:=HasDerivAt.fun_finsetProd (u:=(Finset.univ:Finset (Fin k))) (fun t _=>h t)
  have hpp:=hp.const_mul (T r q)
  have hpp':HasDerivAt (fun y:ℝ=>T r q*∏t:Fin k,(v (q t)+y*(if q t=i then 1 else 0)))
      (T r q*∑s:Fin k,(∏t∈(Finset.univ:Finset (Fin k)).erase s,v (q t))*(if q s=i then 1 else 0)) 0:=by
    simpa only [zero_mul,add_zero,smul_eq_mul] using hpp
  have hE:T r q*(∑s:Fin k,(∏t∈(Finset.univ:Finset (Fin k)).erase s,v (q t))*(if q s=i then 1 else 0))=
      ∑s:Fin k,if q s=i then T r q*∏t∈(Finset.univ:Finset (Fin k)).erase s,v (q t) else 0:=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hq:q s=i <;> simp [hq]
  rw [hE] at hpp'
  exact hpp'

theorem rawTopNativeTensorForceDeriv432(T:R→(Fin k→I)→ℝ)(v:I→ℝ)(i:I):
    deriv (fun t:ℝ=>rawTopNativeTensorPolynomial432 T (fun e=>v e+t*(if e=i then 1 else 0))) 0=
      rawTopNativeTensorForce432 T v i:=(rawTopNativeTensorForceDerivative432 T v i).deriv

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorForceDerivative432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorForceDeriv432
