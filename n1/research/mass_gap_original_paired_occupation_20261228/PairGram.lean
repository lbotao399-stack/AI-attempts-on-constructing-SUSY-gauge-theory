import XuGap.PartnerRow
import XuGap.PencilContinuation

/-!
# The two Gram terms for one quaternionic pair
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I]

def rowGram (f : I → ℂ) := vecMulVec (star f) f

omit [Fintype I] in
theorem bar_rowGram (f : I → ℂ) :
    barBlock (rowGram f) = vecMulVec f (star f) := by
  ext i j
  simp [barBlock,rowGram,vecMulVec_apply,Complex.star_def]

theorem gram_partner [DecidableEq I] {J : CBlock I} (hb : barBlock J = J)
    (hs : Jᵀ = -J) (hq : J * J = -1) (f : I → ℂ) :
    rowGram f * J = J * barBlock (rowGram (partner J f)) := by
  have ht : rowGram f = (vecMulVec f (star f))ᵀ := by
    ext i j
    exact mul_comm _ _
  have hp : J *ᵥ partner J f = star f := by
    rw [shear_skew J hs,partner,vecMul_vecMul,hq,vecMul_neg,vecMul_one,neg_neg]
  rw [ht,shear_transpose,bar_rowGram,shear_product,hp,partner_star hb]

def pairGram (J : CBlock I) (f : I → ℂ) :=
  rowGram f + rowGram (partner J f)

theorem pairGram_real [DecidableEq I] {J : CBlock I} (hb : barBlock J = J)
    (hs : Jᵀ = -J) (hq : J * J = -1) (f : I → ℂ) :
    respectsJ J (pairGram J f) := by
  have he : rowGram (-f) = rowGram f := by
    ext i j
    simp [rowGram,vecMulVec_apply]
  rw [respectsJ,pairGram,add_mul,gram_partner hb hs hq,
      gram_partner hb hs hq (partner J f),partner_twice hb hq,he,
      barBlock_add,mul_add,add_comm]

theorem pairGram_cone (J : CBlock I) (f : I → ℂ) : realCone (pairGram J f) :=
  (realCone_gram f).add (realCone_gram _)

end XuGap

#print axioms XuGap.bar_rowGram
#print axioms XuGap.gram_partner
#print axioms XuGap.pairGram_real
#print axioms XuGap.pairGram_cone
