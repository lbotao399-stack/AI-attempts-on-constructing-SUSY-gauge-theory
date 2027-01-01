import TargetCenteredSusceptibility.Degree

/-! Scalar homogeneity and the exact polynomial transformation of the mass variable. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativeReparam
open Paper Matrix MeasureTheory Polynomial
open DoubledMassTarget DoubledMassNativeJets DoubledMassNativePhase
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- Gaussian substitution and the Berezin Jacobian give homogeneity also for the additive matrix. -/
theorem nativeBerezin_scale (A : FieldOp N) (t : ℂ) :
    berezin (gaussian (t • A))=t^(pfDegree N)*berezin (gaussian A) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq t (n:=2) two_pos
  let T : FieldOp N := r • 1
  have he : Tᵀ*A*T=t • A := by
    unfold T
    rw [transpose_smul,transpose_one,smul_mul_assoc,one_mul,mul_smul_comm,
      mul_one,smul_smul,← pow_two,hr]
  have h := Paper.gaussian_subst T A
  rw [he] at h
  change Paper.subst T (gaussian A)=gaussian (t • A) at h
  rw [← h]
  change Paper.berezinOn (Paper.subst T (gaussian A)) = _
  rw [Paper.berezin_subst]
  congr 1
  unfold T
  rw [Matrix.det_smul,Matrix.det_one,mul_one,comp_card,pow_mul,hr]

def reparam (d : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (d+1), C (P.coeff j)*X^j*(1+X)^(d-j)

theorem reparam_eval (d : ℕ) (P : ℂ[X]) (hp : P.natDegree ≤ d) (t : ℂ)
    (ht : 1+t ≠ 0) :
    (reparam d P).eval t=(1+t)^d*P.eval (t/(1+t)) := by
  rw [reparam,eval_finsetSum,eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [eval_mul,eval_mul,eval_C,eval_pow,eval_X,eval_pow,eval_add,eval_one,eval_X,
    div_pow,← Nat.sub_add_cancel h,pow_add]
  field_simp
  rw [show (d-j)+j-j=d-j by omega]

def rawPoint (cut : Lattice N) (U : GaugeField N) : ℂ[X] :=
  pointPoly (onSpin chargeConj*overlap cut U) (onSpin chargeConj)

theorem rawPoint_reparam (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    rawPoint cut U = reparam (pfDegree N) (centeredPoint cut U) := by
  apply real_segment_ext
  intro t ht _
  have hn : 1+(t:ℂ) ≠ 0 := by exact_mod_cast (show (1:ℝ)+t ≠ 0 by linarith)
  rw [rawPoint,point_eval,reparam_eval _ _ (centeredPoint_degree cut U h) _ hn,
    centeredPoint,point_eval]
  have e : onSpin chargeConj*overlap cut U+(t:ℂ) • onSpin chargeConj =
      (1+(t:ℂ)) • (onSpin chargeConj*overlap cut U +
        ((t:ℂ)/(1+t)) • (onSpin chargeConj*(1-overlap cut U))) := by
    simp only [smul_add,smul_smul,Matrix.mul_sub,Matrix.mul_one,smul_sub]
    have e₁ : (1+(t:ℂ))*((t:ℂ)/(1+t))=t := by field_simp
    rw [e₁,add_smul,one_smul]
    module
  rw [e,nativeBerezin_scale]

end
end DoubledMassNativeReparam
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.nativeBerezin_scale
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.reparam
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.reparam_eval
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.rawPoint
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.rawPoint_reparam
