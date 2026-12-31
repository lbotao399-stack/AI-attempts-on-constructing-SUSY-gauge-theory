import ChargeLimit.ContactGroup
import Paper.Block

/-! Raw to centered is the inverse auxiliary average. In field order
the contraction of i then j has coefficient Cᵢⱼ, with C² = -1. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

abbrev convertRaw (N : ℕ+) := Contact.wick N (-1)
abbrev undo (N : ℕ+) := Contact.wick N 1

lemma inverse (A : Grassmann N) : undo N (convertRaw N A) = A := Contact.wick_right 1 A
lemma invert (A : Grassmann N) : convertRaw N (undo N A) = A := Contact.wick_left 1 A

lemma skew (i j : Component N) : C N j i = -C N i j :=
  congrArg (fun L : FieldOp N => L i j) charge_transpose

lemma contract (D : FieldOp N) : C N * (C N * D) = -D := by
  rw [← Matrix.mul_assoc,C,spin_mul,charge_sq,spin_neg,spin_one,neg_mul,one_mul]

def delta (i : Component N) : Grassmann N →ₗ[ℂ] Grassmann N :=
  ∑ p, C N p i • Paper.deriv p

lemma delta_eq (i : Component N) (X : Grassmann N) :
    delta i X = ∑ p, C N p i • Paper.deriv p X := by
  rw [delta,LinearMap.sum_apply]
  rfl

def append (i : Component N) : Grassmann N →ₗ[ℂ] Grassmann N :=
  LinearMap.mulRight ℂ (gluino i) + delta i

lemma append_eq (i : Component N) (X : Grassmann N) :
    append i X = X * gluino i + delta i X := rfl

lemma insert (A : Grassmann N) (i : Component N) :
    convertRaw N (A * gluino i) = append i (convertRaw N A) := by
  rw [convertRaw,Contact.wick_insert,append_eq,delta_eq]
  refine congrArg (_ + ·) (Finset.sum_congr rfl (fun p _ => ?_))
  rw [Contact.wick_deriv,neg_one_mul,skew i]

lemma delta_gen (i j : Component N) (X : Grassmann N) :
    delta j (X * gluino i) = C N i j • X - delta j X * gluino i := by
  have d (p : Component N) : Paper.deriv p (X * gluino i) =
      (if p = i then X else 0) - Paper.deriv p X * gluino i := deriv_gen p i X
  rw [delta_eq,delta_eq,Finset.sum_mul]
  simp only [d,smul_sub,Finset.sum_sub_distrib,smul_mul_assoc,smul_ite,smul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

end ChargeLimit.Center
