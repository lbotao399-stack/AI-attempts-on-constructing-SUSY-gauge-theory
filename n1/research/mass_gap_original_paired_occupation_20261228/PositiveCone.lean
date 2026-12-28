import XuGap.OverlapOrthogonality

/-!
# A real quadratic cone and its strict interior

No orientation or quaternionic hypothesis is needed here.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open scoped ComplexOrder

variable {I : Type*} [Fintype I]

def realCone (Z : CBlock I) : Prop := ∀ v, 0 ≤ pairQuadratic Z v

theorem pairQuadratic_add (Z W : CBlock I) (v : I → ℂ) :
    pairQuadratic (Z+W) v = pairQuadratic Z v + pairQuadratic W v := by
  rw [pairQuadratic,add_mulVec,dotProduct_add,Complex.add_re]
  rfl

theorem pairQuadratic_smul (t : ℝ) (Z : CBlock I) (v : I → ℂ) :
    pairQuadratic (t • Z) v = t * pairQuadratic Z v := by
  rw [pairQuadratic,smul_mulVec_assoc,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
  rfl

theorem realCone_zero : realCone (0 : CBlock I) := by
  intro v
  simp [pairQuadratic]

theorem realCone.add {Z W : CBlock I} (hz : realCone Z) (hw : realCone W) :
    realCone (Z+W) := by
  intro v
  rw [pairQuadratic_add]
  exact add_nonneg (hz v) (hw v)

theorem realCone.scale {Z : CBlock I} (hz : realCone Z) {t : ℝ} (ht : 0 ≤ t) :
    realCone (t • Z) := by
  intro v
  rw [pairQuadratic_smul]
  exact mul_nonneg ht (hz v)

theorem realCone_gram (f : I → ℂ) : realCone (vecMulVec (star f) f) := by
  intro v
  have h : vecMulVec (star f) f *ᵥ v = (f ⬝ᵥ v) • star f := by
    funext i
    simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [pairQuadratic,h,dotProduct_smul,smul_eq_mul,star_dotProduct_star]
  exact (Complex.nonneg_iff.mp (mul_star_self_nonneg (f ⬝ᵥ v))).1

variable [DecidableEq I]

theorem pairQuadratic_one_pos {v : I → ℂ} (hv : v ≠ 0) :
    0 < pairQuadratic (1 : CBlock I) v := by
  rw [pairQuadratic,one_mulVec]
  exact (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1

theorem realCone.interior {Z : CBlock I} (hz : realCone Z)
    {t : ℝ} (ht : 0 ≤ t) (h1 : t < 1) (v : I → ℂ) (hv : v ≠ 0) :
    0 < pairQuadratic ((1-t) • (1 : CBlock I) + t • Z) v := by
  rw [pairQuadratic_add,pairQuadratic_smul,pairQuadratic_smul]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr h1) (pairQuadratic_one_pos hv)) (mul_nonneg ht (hz v))

end XuGap

#print axioms XuGap.pairQuadratic_add
#print axioms XuGap.pairQuadratic_smul
#print axioms XuGap.realCone_zero
#print axioms XuGap.realCone.add
#print axioms XuGap.realCone.scale
#print axioms XuGap.realCone_gram
#print axioms XuGap.pairQuadratic_one_pos
#print axioms XuGap.realCone.interior
