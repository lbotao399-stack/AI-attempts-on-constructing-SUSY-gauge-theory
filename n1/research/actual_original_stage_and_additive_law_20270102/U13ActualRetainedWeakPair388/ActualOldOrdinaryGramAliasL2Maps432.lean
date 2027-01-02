import ActualOldOrdinaryGramL2Vector432
import ActualOldOrdinaryAliasGraphVectorReads432
/-! True actual alias up/down and block-diagonal graph read maps.
The L² estimates use exact product occurrence sums and
Cauchy-Schwarz over the same alias roster, not dimension factors. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 1500000
variable {A:Type*}[Fintype A][DecidableEq A]

theorem actualOldOrdinaryGramL2VecSqrt432{I:Type*}[Fintype I](f:I→ℂ):
    actualOldOrdinaryGramL2Vec432 f=Real.sqrt (∑i,‖f i‖^2):=
  EuclideanSpace.norm_eq _

theorem actualOldOrdinaryGramAliasUpL2432(t:A→ℂ)(b:Fin 2→ℂ):
    actualOldOrdinaryGramL2Vec432 (fun r:A×Fin 2=>t r.1*b r.2)=
      actualOldOrdinaryGramL2Vec432 t*actualOldOrdinaryGramL2Vec432 b:=by
  rw [actualOldOrdinaryGramL2VecSqrt432,actualOldOrdinaryGramL2VecSqrt432 t,
    actualOldOrdinaryGramL2VecSqrt432 b,Fintype.sum_prod_type]
  simp_rw [norm_mul,mul_pow,←Finset.mul_sum]
  rw [←Finset.sum_mul,Real.sqrt_mul (by positivity)]

theorem actualOldOrdinaryGramAliasSliceL2432(f:A×Fin 2→ℂ)(a:A):
    actualOldOrdinaryGramL2Vec432 (fun i:Fin 2=>f (a,i))≤actualOldOrdinaryGramL2Vec432 f:=by
  have h:actualOldOrdinaryGramL2Vec432 (fun i:Fin 2=>f (a,i))^2≤actualOldOrdinaryGramL2Vec432 f^2:=by
    rw [actualOldOrdinaryGramL2ProdSq432]
    exact Finset.single_le_sum (fun i _=>sq_nonneg (actualOldOrdinaryGramL2Vec432 (fun j:Fin 2=>f (i,j)))) (Finset.mem_univ a)
  nlinarith [actualOldOrdinaryGramL2VecNonneg432 (fun i:Fin 2=>f (a,i)),actualOldOrdinaryGramL2VecNonneg432 f]

theorem actualOldOrdinaryGramAliasDownL2432(t:A→ℂ)(f:A×Fin 2→ℂ):
    actualOldOrdinaryGramL2Vec432 (fun i:Fin 2=>∑a:A,t a*f (a,i))≤
      actualOldOrdinaryGramL2Vec432 t*actualOldOrdinaryGramL2Vec432 f:=by
  let F:=fun a:A=>t a•(fun i:Fin 2=>f (a,i))
  have h:(fun i:Fin 2=>∑a:A,t a*f (a,i))=∑a,F a:=by
    funext i;simp [F,Finset.sum_apply]
  rw [h]
  apply (actualOldOrdinaryGramL2VecSum432 F).trans
  simp_rw [F,actualOldOrdinaryGramL2VecSmul432]
  calc
    _≤Real.sqrt (∑a:A,‖t a‖^2)*
        Real.sqrt (∑a:A,actualOldOrdinaryGramL2Vec432 (fun i:Fin 2=>f (a,i))^2):=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _=_:=by
      rw [←actualOldOrdinaryGramL2VecSqrt432 t,←actualOldOrdinaryGramL2ProdSq432,Real.sqrt_sq (actualOldOrdinaryGramL2VecNonneg432 f)]

theorem actualOldOrdinaryGramAliasDiagL2432(X:A→Matrix (Fin 2) (Fin 2) ℂ)(f:A×Fin 2→ℂ)
    (D:ℝ)(hD:0≤D)(hX:∀a,‖X a‖≤D):
    actualOldOrdinaryGramL2Vec432 (fun r:A×Fin 2=>(X r.1*ᵥ(fun i=>f (r.1,i))) r.2)≤
      D*actualOldOrdinaryGramL2Vec432 f:=by
  let F:=fun r:A×Fin 2=>(X r.1*ᵥ(fun i=>f (r.1,i))) r.2
  have h(a:A):actualOldOrdinaryGramL2Vec432 (fun i:Fin 2=>F (a,i))≤
      D*actualOldOrdinaryGramL2Vec432 (fun i:Fin 2=>f (a,i)):=
    (actualOldOrdinaryGramL2MulVec432 (X a) (fun i=>f (a,i))).trans
      (mul_le_mul_of_nonneg_right (hX a) (actualOldOrdinaryGramL2VecNonneg432 _))
  have hsq:actualOldOrdinaryGramL2Vec432 F^2≤(D*actualOldOrdinaryGramL2Vec432 f)^2:=by
    rw [actualOldOrdinaryGramL2ProdSq432,mul_pow,actualOldOrdinaryGramL2ProdSq432]
    calc
      _≤∑a:A,(D*actualOldOrdinaryGramL2Vec432 (fun i:Fin 2=>f (a,i)))^2:=
        Finset.sum_le_sum fun a _=>pow_le_pow_left₀ (actualOldOrdinaryGramL2VecNonneg432 _) (h a) 2
      _=_:=by simp_rw [mul_pow,←Finset.mul_sum]
  exact (by nlinarith [actualOldOrdinaryGramL2VecNonneg432 F,
    mul_nonneg hD (actualOldOrdinaryGramL2VecNonneg432 f)] : actualOldOrdinaryGramL2Vec432 F≤D*actualOldOrdinaryGramL2Vec432 f)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramAliasUpL2432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramAliasSliceL2432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramAliasDownL2432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramAliasDiagL2432
