import ChargeLimit.CenterEven
import ChargeLimit.CenterForm
import ChargeLimit.CenterRow

/-! Complete ordered cubic conversion. The local contraction and
the two kinds of cross contact stay separate, even at repeated sites. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

def cubic (D : FieldOp N) (i : Component N) : Grassmann N :=
  form (C N * D) * gluino i + ((1/2:ℂ) * trace D) • gluino i - row D i

lemma append_quadratic (h : (C N * D)ᵀ = -(C N * D)) (i : Component N) :
    append i (quadratic D) = cubic D i := by
  rw [append_eq,quadratic,map_add,map_smul,form_delta h,delta_one,smul_zero,
    add_zero,add_mul,smul_mul_assoc,one_mul,← sub_eq_add_neg]
  rfl

theorem internal (h : (C N * D)ᵀ = -(C N * D)) (i : Component N) :
    convertRaw N (form (C N * D) * gluino i) = cubic D i := by
  rw [insert,form_alone h,append_quadratic h]

theorem full (h : (C N * D)ᵀ = -(C N * D)) (i : Component N) (A : Grassmann N) :
    convertRaw N (A * (form (C N * D) * gluino i)) =
      convertRaw N A * cubic D i + delta i (convertRaw N A) * quadratic D -
        append i (external D (convertRaw N A)) := by
  rw [← mul_assoc,insert,form_right h,map_sub,even_append (quadratic_even D),
    append_quadratic h]

lemma separated (h : (C N * D)ᵀ = -(C N * D)) (A : Grassmann N)
    (hs : delta i (convertRaw N A) = 0) :
    convertRaw N (A * (form (C N * D) * gluino i)) =
      convertRaw N A * cubic D i - append i (external D (convertRaw N A)) := by
  rw [full h,hs,zero_mul,add_zero]

end ChargeLimit.Center
