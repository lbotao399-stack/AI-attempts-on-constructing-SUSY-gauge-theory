import ActualOldOrdinaryGramSparseL2Operator432
import ActualOldOrdinaryBandStripSchwarz432
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Entrywise holomorphic actual nonsingular inverse with the
original determinant/adjugate, not independently selected values. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 1500000
variable {I:Type*}[Fintype I][DecidableEq I]
theorem actualOldOrdinaryGramDetAnalytic432(A:HistMomentum→Matrix I I ℂ)(S:Set HistMomentum)
    (hA:∀i j,DifferentiableOn ℂ (fun p=>A p i j) S):
    DifferentiableOn ℂ (fun p=>(A p).det) S:=by
  classical
  simp only [Matrix.det_apply']
  apply DifferentiableOn.fun_sum;intro σ _
  apply DifferentiableOn.mul (differentiableOn_const _)
  have hprod(T:Finset I):DifferentiableOn ℂ (fun p=>∏i∈T,A p (σ i) i) S:=by
    induction T using Finset.induction_on with
    | empty=>simp
    | @insert a T ha ih=>
      simp_rw [Finset.prod_insert ha]
      exact (hA (σ a) a).mul ih
  exact hprod _
theorem actualOldOrdinaryGramInverseAnalytic432(A:HistMomentum→Matrix I I ℂ)(S:Set HistMomentum)
    (hA:∀i j,DifferentiableOn ℂ (fun p=>A p i j) S)(hU:∀p∈S,IsUnit (A p)):
    ∀i j,DifferentiableOn ℂ (fun p=>(A p)⁻¹ i j) S:=by
  intro i j
  have hd:=actualOldOrdinaryGramDetAnalytic432 A S hA
  have hD:∀p∈S,(A p).det≠0:=fun p hp=>(isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hU p hp)))
  have ha:DifferentiableOn ℂ (fun p=>(A p).adjugate i j) S:=by
    simp only [Matrix.adjugate_apply]
    apply actualOldOrdinaryGramDetAnalytic432
    intro a b
    by_cases h:a=j
    · subst a
      simpa using (differentiableOn_const (Pi.single i (1:ℂ) b) : DifferentiableOn ℂ (fun _:HistMomentum=>Pi.single i (1:ℂ) b) S)
    · simpa [Matrix.updateRow,h] using hA a b
  have hi:DifferentiableOn ℂ (fun p=>(A p).det⁻¹) S:=hd.inv hD
  have he:DifferentiableOn ℂ (fun p=>(A p).det⁻¹*(A p).adjugate i j) S:=hi.mul ha
  simpa [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv] using he
theorem actualOldOrdinaryGramEntryOperator432(A:Matrix I I ℂ)(i j:I):‖A i j‖≤‖A‖:=by
  let v:I→ℂ:=Pi.single j 1
  have hv:actualOldOrdinaryGramL2Vec432 v=1:=by
    have hs:actualOldOrdinaryGramL2Vec432 v^2=1:=by
      rw [actualOldOrdinaryGramL2VecSq432,Finset.sum_eq_single j]
      · simp [v]
      · intro k _ hk;simp [v,Pi.single_apply,hk]
      · simp
    nlinarith [actualOldOrdinaryGramL2VecNonneg432 v]
  have hread:(A*ᵥ v) i=A i j:=by simp [v,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
  have hsingle:‖(A*ᵥ v) i‖≤actualOldOrdinaryGramL2Vec432 (A*ᵥ v):=by
    have h:‖(A*ᵥ v) i‖^2≤actualOldOrdinaryGramL2Vec432 (A*ᵥ v)^2:=by
      rw [actualOldOrdinaryGramL2VecSq432]
      exact Finset.single_le_sum (fun k _=>sq_nonneg (‖(A*ᵥ v) k‖)) (Finset.mem_univ i)
    nlinarith [norm_nonneg ((A*ᵥ v) i),actualOldOrdinaryGramL2VecNonneg432 (A*ᵥ v)]
  rw [←hread]
  exact hsingle.trans ((actualOldOrdinaryGramL2MulVec432 A v).trans_eq (by rw [hv,mul_one]))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramDetAnalytic432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramInverseAnalytic432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramEntryOperator432
