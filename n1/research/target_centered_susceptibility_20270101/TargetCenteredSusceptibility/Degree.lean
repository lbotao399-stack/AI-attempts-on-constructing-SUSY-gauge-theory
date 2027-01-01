import TargetCenteredSusceptibility.First

/-! The native centered mass polynomial has degree at most six times the site count. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativeReparam
open Paper Matrix MeasureTheory Polynomial
open DoubledMassTarget DoubledMassNativeJets DoubledMassNativePhase
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

def pfDegree (N : ℕ+) : ℕ := Fintype.card (Lattice N × Fin 3 × Bool)

theorem pfDegree_eq (N : ℕ+) : pfDegree N=6*Fintype.card (Lattice N) := by
  unfold pfDegree
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem comp_card (N : ℕ+) : Fintype.card (Component N)=2*pfDegree N := by
  have e := Fintype.card_congr (pairs N).symm
  calc
    _ = Fintype.card ((Lattice N × Fin 3 × Bool) × Bool) := e
    _ = _ := by
      rw [Fintype.card_prod,Fintype.card_bool]
      unfold pfDegree
      omega

theorem degree_two (N : ℕ+) : 2 ≤ pfDegree N := by
  rw [pfDegree_eq]
  have h : 0 < Fintype.card (Lattice N) := Fintype.card_pos
  omega

/-- Use the original native Pfaffian's literal pairing/permutation sum. -/
def pfLine (A B : FieldOp N) : ℂ[X] :=
  ∑ s : Equiv.Perm ((Lattice N × Fin 3 × Bool) × Bool),
    C ((Equiv.Perm.sign s : ℤ):ℂ) *
      ∏ i : Lattice N × Fin 3 × Bool,
        (C (A (pairs N (s (i,false))) (pairs N (s (i,true)))) +
          C (B (pairs N (s (i,false))) (pairs N (s (i,true))))*X)

theorem pfLine_eval (A B : FieldOp N) (t : ℂ) :
    (pfLine A B).eval t = pfaffian (pairs N) (A+t • B) := by
  unfold pfLine pfaffian
  simp only [eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  ring

theorem pfLine_degree (A B : FieldOp N) : (pfLine A B).natDegree ≤ pfDegree N := by
  unfold pfLine
  apply natDegree_sum_le_of_forall_le
  intro s _
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i : Lattice N × Fin 3 × Bool, (1:ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      apply (natDegree_add_le _ _).trans
      exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
    _ = _ := by simp [pfDegree]

theorem real_segment_ext {P Q : ℂ[X]}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → P.eval (t:ℂ)=Q.eval (t:ℂ)) : P=Q := by
  refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
    ((Set.Ioc_infinite (zero_lt_one : (0:ℝ)<1)).image Complex.ofReal_injective.injOn))
  rintro z ⟨t,ht,rfl⟩
  exact h t ht.1 ht.2

/-- The normal-matrix Pfaffian/Berezin orientation is exactly that of
Paper.Partition.gluino_berezin, with one common massIntegral. -/
theorem centeredPoint_pf (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    centeredPoint cut U =
    C (massIntegral N / pfaffian (pairs N) (onSpin chargeConj)) *
      pfLine (onSpin chargeConj*overlap cut U)
        (onSpin chargeConj*(1-overlap cut U)) := by
  apply real_segment_ext
  intro t _ _
  rw [centeredPoint_eval cut U h,eval_mul,eval_C,pfLine_eval]
  have e : onSpin chargeConj*overlap cut U +
      (t:ℂ) • (onSpin chargeConj*(1-overlap cut U)) =
      onSpin chargeConj*massive cut U t := by
    unfold massive
    simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
      smul_sub,sub_smul,one_smul]
    module
  rw [e]
  unfold gluinoIntegral
  rw [add_zero]
  ring

theorem centeredPoint_degree (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    (centeredPoint cut U).natDegree ≤ pfDegree N := by
  rw [centeredPoint_pf cut U h]
  exact (natDegree_C_mul_le _ _).trans (pfLine_degree _ _)

end
end DoubledMassNativeReparam
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.pfDegree
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.pfDegree_eq
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.comp_card
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.degree_two
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.pfLine
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.pfLine_eval
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.pfLine_degree
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.real_segment_ext
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.centeredPoint_pf
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.centeredPoint_degree
