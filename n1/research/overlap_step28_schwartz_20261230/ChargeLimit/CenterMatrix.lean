import ChargeLimit.CenterInsert

/-! Collect the local C contractions before any summation over
external sites. No inverse appears in these identities. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

lemma transpose_entry (h : Mᵀ = -M) (i j : Component N) : M j i = -M i j :=
  congrArg (fun B : FieldOp N => B i j) h

lemma contracted (D : FieldOp N) (p q : Component N) :
    ∑ j, (C N * D) j q * C N p j = - D p q := by
  have h := congrArg (fun M : FieldOp N => M p q) (contract D)
  rw [Matrix.mul_apply,Matrix.neg_apply] at h
  exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans h

lemma traced (D : FieldOp N) :
    ∑ j, ∑ k, (C N * D) j k * C N j k = trace D := by
  rw [Finset.sum_comm,trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    _ = -(∑ j, (C N * D) j k * C N k j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [skew k j,mul_neg]
    _ = _ := by rw [contracted,neg_neg]; rfl

lemma aggregate (D : FieldOp N) (k : Component N) (X : Grassmann N) :
    ∑ j, (C N * D) j k • delta j X = -∑ p, D p k • Paper.deriv p X := by
  simp only [delta_eq,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_smul,contracted,neg_smul]

lemma aggregated (D : FieldOp N) (X : Grassmann N)
    (L : Component N → Grassmann N →ₗ[ℂ] Grassmann N) :
    ∑ j, ∑ k, (C N * D) j k • L k (delta j X) =
      -∑ p, ∑ k, D p k • L k (Paper.deriv p X) := by
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun p k => D p k • _),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := congrArg (L k) (aggregate D k X)
  simpa only [map_sum,map_smul,map_neg] using h

end ChargeLimit.Center
