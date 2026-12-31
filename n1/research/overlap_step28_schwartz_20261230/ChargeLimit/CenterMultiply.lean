import ChargeLimit.CenterPair
import ChargeLimit.CenterMatrix

/-! Termwise decomposition of an ordered quadratic insertion, with
an arbitrary external polynomial on the left. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

def expand (M : FieldOp N) (X : Grassmann N) :=
  (1/2:ℂ) • ∑ j, ∑ k, M j k • append k (append j X)

lemma expansion (M : FieldOp N) (A : Grassmann N) :
    convertRaw N (A * form M) = expand M (convertRaw N A) := by
  have hf : form M = (1/2:ℂ) •
      ∑ j, ∑ k, M j k • (gluino j * gluino k) := rfl
  simp only [hf,mul_smul_comm,Finset.mul_sum,map_smul,map_sum,pair,expand]

lemma principal (M : FieldOp N) (X : Grassmann N) :
    (1/2:ℂ) • (∑ j, ∑ k, M j k • (X * (gluino j * gluino k))) = X * form M := by
  simp only [form,mul_smul_comm,Finset.mul_sum]
  rfl

lemma contraction (D : FieldOp N) (X : Grassmann N) :
    (∑ j, ∑ k, (C N * D) j k • C N j k • X) = trace D • X := by
  simp only [smul_smul,← Finset.sum_smul,traced]

def quadratic (D : FieldOp N) : Grassmann N :=
  form (C N * D) + ((1/2:ℂ) * trace D) • 1

lemma quadratic_mul (D : FieldOp N) (X : Grassmann N) :
    X * quadratic D = X * form (C N * D) + (1/2:ℂ) • trace D • X := by
  rw [quadratic,mul_add,mul_smul_comm,mul_one,smul_smul]

end ChargeLimit.Center
