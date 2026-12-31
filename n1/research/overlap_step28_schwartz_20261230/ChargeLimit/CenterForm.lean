import ChargeLimit.CenterSums
import ChargeLimit.CenterMultiply

/-! Full Wick conversion of an even quadratic insertion. Each cross
term has D with one index at a derivative of the external polynomial. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

theorem expand_eq (h : (C N * D)ᵀ = -(C N * D)) (X : Grassmann N) :
    expand (C N * D) X = X * quadratic D - external D X := by
  have e : (∑ j, ∑ k, (C N * D) j k • (delta j X * gluino k)) =
      singleSum (C N * D) X := rfl
  simp only [expand,append_pair,smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [principal,contraction,e,reverseSum h,single_eq,double_eq,quadratic_mul,external_eq]
  module

theorem form_right (h : (C N * D)ᵀ = -(C N * D)) (A : Grassmann N) :
    convertRaw N (A * form (C N * D)) =
      convertRaw N A * quadratic D - external D (convertRaw N A) := by
  rw [expansion,expand_eq h]

lemma external_one (D : FieldOp N) : external D 1 = 0 := by
  simp [external,Paper.deriv_one]

theorem form_alone (h : (C N * D)ᵀ = -(C N * D)) :
    convertRaw N (form (C N * D)) = quadratic D := by
  simpa only [one_mul,one,external_one,sub_zero] using form_right h 1

end ChargeLimit.Center
