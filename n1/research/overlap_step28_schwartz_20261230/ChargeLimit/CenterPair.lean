import ChargeLimit.CenterInsert

/-! One ordered pair on the right of any external polynomial.
All internal, single external and double external terms are explicit. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

lemma append_pair (X : Grassmann N) (j k : Component N) :
    append k (append j X) =
      X * (gluino j * gluino k) + C N j k • X +
        (delta j X * gluino k - delta k X * gluino j) + delta k (delta j X) := by
  rw [append_eq,append_eq,map_add,delta_gen,add_mul,mul_assoc]
  abel

lemma pair (A : Grassmann N) (j k : Component N) :
    convertRaw N (A * (gluino j * gluino k)) =
      append k (append j (convertRaw N A)) := by
  rw [← mul_assoc,insert,insert]

lemma single (i : Component N) : convertRaw N (gluino i) = gluino i :=
  Contact.wick_gen _ _

lemma one (N : ℕ+) : convertRaw N 1 = 1 := Contact.wick_unit _ _

lemma delta_one (i : Component N) : delta i 1 = 0 := by
  simp [delta_eq,Paper.deriv_one]

lemma delta_single (i j : Component N) : delta j (gluino i) = C N i j • 1 := by
  simpa only [one_mul,delta_one,zero_mul,sub_zero] using delta_gen i j 1

theorem triple (i j k : Component N) :
    convertRaw N (gluino i * gluino j * gluino k) =
      gluino i * gluino j * gluino k + C N i j • gluino k -
        C N i k • gluino j + C N j k • gluino i := by
  rw [insert,insert,single,append_pair,mul_assoc,delta_single,delta_single,
    map_smul,delta_one,smul_zero,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul]
  abel

end ChargeLimit.Center
