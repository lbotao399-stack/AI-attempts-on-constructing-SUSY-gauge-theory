import XuGap.PairedFrame

/-!
# The antilinear partner on ordered source rows

Use row coordinates. In particular the sign of the partner is
the one appropriate to sources acting on the left of the field.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I]

def partner (J : CBlock I) (f : I → ℂ) := star f ᵥ* J

theorem star_row (f : I → ℂ) (A : CBlock I) :
    star (f ᵥ* A) = star f ᵥ* barBlock A := by
  funext i
  simp only [Pi.star_apply,vecMul,dotProduct,star_sum,map_mul,
    barBlock,Matrix.map_apply,Complex.star_def]

theorem partner_star {J : CBlock I} (hj : barBlock J = J) (f : I → ℂ) :
    star (partner J f) = f ᵥ* J := by
  rw [partner,star_row,hj,star_star]

theorem partner_twice [DecidableEq I] {J : CBlock I} (hb : barBlock J = J)
    (hj : J * J = -1) (f : I → ℂ) : partner J (partner J f) = -f := by
  change star (partner J f) ᵥ* J = -f
  rw [partner_star hb,vecMul_vecMul,hj,vecMul_neg,vecMul_one]

variable {n : ℕ} [NeZero n]

def signedChiral (f : Slot n → ℂ) (s : ℂ) : Prop :=
  (s = 1 ∨ s = -1) ∧ f ᵥ* chir = s • f

variable {f : Slot n → ℂ} {s : ℂ}

theorem signedChiral.starRow (h : signedChiral f s) : signedChiral (star f) s := by
  refine ⟨h.1,?_⟩
  rw [← original_chir_real n,← star_row,h.2]
  rcases h.1 with rfl|rfl <;> simp

theorem signedChiral.partner (h : signedChiral f s) :
    signedChiral (XuGap.partner (originalJ n) f) s := by
  refine ⟨h.1,?_⟩
  rw [XuGap.partner,vecMul_vecMul,originalJ_chir,← vecMul_vecMul,h.starRow.2,vecMul_smul]

theorem signedChiral.charge (h : signedChiral f s) :
    XuGap.ActualFiniteSU2OverlapU01.charge *ᵥ star f = s • XuGap.partner (originalJ n) f := by
  rw [originalJ_charge,neg_mulVec,← mulVec_mulVec,← vecMul_transpose chir (star f),original_chir_transpose,
      h.starRow.2,mulVec_smul,shear_skew _ (originalJ_skew n),smul_neg,neg_neg, XuGap.partner]

end XuGap

#print axioms XuGap.star_row
#print axioms XuGap.partner_star
#print axioms XuGap.partner_twice
#print axioms XuGap.signedChiral.starRow
#print axioms XuGap.signedChiral.partner
#print axioms XuGap.signedChiral.charge
