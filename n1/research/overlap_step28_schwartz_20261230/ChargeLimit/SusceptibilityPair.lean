import ChargeLimit.SusceptibilityDelta

/-! Right insertion on a truncated polynomial. The second insertion
separates the principal part from an internal contraction. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

def subtract (N : ℕ+) (j : ℕ) : Grassmann N :=
  scalar N ^ j - (j:ℂ) • scalar N ^ (j-1)

lemma first (p : Component N) (j : ℕ) :
    append p (scalar N ^ j) = subtract N j * gluino p := by
  rw [Center.append_eq,remove_all,neg_smul,← sub_eq_add_neg,subtract,sub_mul,smul_mul_assoc]

lemma second (p q : Component N) (j : ℕ) :
    append q (scalar N ^ j * gluino p) =
      subtract N j * (gluino p * gluino q) + C N p q • scalar N ^ j := by
  have hs : gluino q * gluino p = -(gluino p * gluino q) := gen_swap q p
  rw [Center.append_eq,Center.delta_gen,remove_all,smul_mul_assoc,mul_assoc,mul_assoc,
    hs,mul_neg,neg_smul,smul_neg,neg_neg,subtract,sub_mul,smul_mul_assoc]
  abel

def partialPair (X : Grassmann N) :=
  (1/2:ℂ) • ∑ p, ∑ q, C N p q • append q (X * gluino p)

lemma pairing (X : Grassmann N) :
    (1/2:ℂ) • (∑ p, ∑ q, C N p q • C N p q • X) = (pairsCount N:ℂ) • X := by
  have h := Center.contraction (1 : FieldOp N) X
  rw [Matrix.mul_one] at h
  rw [h,smul_smul,trace]

lemma partial_eq (N : ℕ+) (j : ℕ) :
    partialPair (scalar N ^ j) =
      subtract N j * scalar N + (pairsCount N:ℂ) • scalar N ^ j := by
  simp only [partialPair,second,smul_add,Finset.sum_add_distrib]
  rw [Center.principal,pairing]
  rfl

end ChargeLimit.Susceptibility
