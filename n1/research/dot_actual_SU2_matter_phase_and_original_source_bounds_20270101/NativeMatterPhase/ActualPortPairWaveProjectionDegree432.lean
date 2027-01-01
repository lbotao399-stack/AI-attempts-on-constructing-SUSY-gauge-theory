import YM.CF.Fock.Glacier
import YM.CF.Fock.Compressed
/-! The actual full pairWave on P C Pᵀ cannot occupy degrees above rank P;
its rank-P component is exactly the actual filled line. This is the
finite support fact needed for an exact oriented top-Pfaffian comparison. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 500000

theorem actualPortLineIsGradeQuant432(P:Op n)(hP:IsStarProjection P)
    (r:ℕ)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n):
    lineOp P=selector n r*quant P:=by
  unfold lineOp
  rw [hr]
  simp_rw [choose_nat _ _ _ hcap,ite_smul,one_smul,zero_smul]
  rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_of_le hcap)),selector_quant]

theorem actualPortQuantProjectionUpperZero432(P:Op n)(hP:IsStarProjection P)
    (r:ℕ)(hr:P.trace=(r:ℂ))(z:Wave n)(t:Finset n)(ht:r<t.card):
    (acts (quant P) z).ofLp t=0:=by
  obtain ⟨U,s,hs⟩:=spot_projection P hP
  have hsr:s.card=r:=by rw [hs,trace_twist,trace_cut] at hr;exact_mod_cast hr
  rw [hs,quant_twist,twist_formula,act_mul,act_mul,quantCut]
  rw [act_at]
  apply Finset.sum_eq_zero
  intro u hu
  rw [cut_apply]
  by_cases hu':u∈s.powerset
  · rw [if_pos hu']
    change quant U.val t u*((acts (star (quantU U).val) z).ofLp u)=0
    have hne:t.card≠u.card:=by
      have hle:=card_le_card (mem_powerset.mp hu')
      omega
    rw [quant_grade U.val t u hne,zero_mul]
  · rw [if_neg hu',mul_zero]

theorem actualPortPairWaveProjectionUpperZero432(P C:Op n)(hP:IsStarProjection P)
    (r:ℕ)(hr:P.trace=(r:ℂ))(t:Finset n)(ht:r<t.card):
    (pairWave (P*C*Pᵀ)).ofLp t=0:=by
  rw [←pair_cov P C]
  exact actualPortQuantProjectionUpperZero432 P hP r hr _ t ht

theorem actualPortPairWaveProjectionTop432(P C:Op n)(hP:IsStarProjection P)
    (r:ℕ)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)(t:Finset n)(ht:r≤t.card):
    (filled P C).ofLp t=(pairWave (P*C*Pᵀ)).ofLp t:=by
  unfold filled
  rw [actualPortLineIsGradeQuant432 P hP r hr hcap,act_mul,pair_cov,selector,cut_apply]
  by_cases he:t.card=r
  · rw [if_pos (by simp [he])]
  · rw [if_neg (by simp [he]),actualPortPairWaveProjectionUpperZero432 P C hP r hr t (lt_of_le_of_ne ht (Ne.symm he))]
end
end Paper
#print axioms Paper.actualPortLineIsGradeQuant432
#print axioms Paper.actualPortQuantProjectionUpperZero432
#print axioms Paper.actualPortPairWaveProjectionTop432
