import ChargeLimit.CenterMatrix

/-! The two possible single cross contractions give the same term
by skewness. The double contraction retains the ordered derivatives. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

def external (D : FieldOp N) (X : Grassmann N) :=
  ∑ p, ∑ k, D p k • (Paper.deriv p X * gluino k + (1/2:ℂ) • delta k (Paper.deriv p X))

def singleSum (M : FieldOp N) (X : Grassmann N) :=
  ∑ j, ∑ k, M j k • (delta j X * gluino k)

lemma reverseSum (h : Mᵀ = -M) (X : Grassmann N) :
    ∑ j, ∑ k, M j k • (delta k X * gluino j) = -singleSum M X := by
  rw [Finset.sum_comm,singleSum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [transpose_entry h k j,neg_smul]

lemma single_eq (D : FieldOp N) (X : Grassmann N) :
    singleSum (C N * D) X =
      -∑ p, ∑ k, D p k • (Paper.deriv p X * gluino k) :=
  aggregated D X (fun k => LinearMap.mulRight ℂ (gluino k))

lemma double_eq (D : FieldOp N) (X : Grassmann N) :
    ∑ j, ∑ k, (C N * D) j k • delta k (delta j X) =
      -∑ p, ∑ k, D p k • delta k (Paper.deriv p X) :=
  aggregated D X delta

lemma external_eq (D : FieldOp N) (X : Grassmann N) :
    external D X =
      (∑ p, ∑ k, D p k • (Paper.deriv p X * gluino k)) +
      (1/2:ℂ) • ∑ p, ∑ k, D p k • delta k (Paper.deriv p X) := by
  simp only [external,smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,
    mul_comm (1/2:ℂ)]

end ChargeLimit.Center
