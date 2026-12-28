import XuGap.PairShape

/-!
# Quaternionic structure on the doubled space
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem barBlocks (A B C D : CBlock I) :
    barBlock (fromBlocks A B C D) =
    fromBlocks (barBlock A) (barBlock B) (barBlock C) (barBlock D) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem respectsJ.blocks {A B C D J : CBlock I} (ha : respectsJ J A)
    (hb : respectsJ J B) (hc : respectsJ J C) (hd : respectsJ J D) :
    respectsJ (jointForm J J) (fromBlocks A B C D) := by
  unfold respectsJ at *
  simp only [jointForm,barBlocks,fromBlocks_multiply,zero_mul,mul_zero,
    zero_add,add_zero,ha,hb,hc,hd]

theorem joint_det_one [DecidableEq I] {J : CBlock I} (hd : J.det = 1) :
    (jointForm J J).det = 1 := by
  rw [jointForm,det_fromBlocks_zero₂₁,hd,one_mul]

variable {n : ℕ} [NeZero n] {D Z : Op n}

def jointJ (n : ℕ) [NeZero n] := jointForm (originalJ n) (originalJ n)

theorem pairShape.real (hd : pairShape D) (hz : pairShape Z) :
    respectsJ (jointJ n) (pairPencil charge D Z) := by
  have hc := originalJ_charge_real n
  have he := hc.mul hz.1
  exact ((hc.mul hd.1).add he).blocks he he (hc.neg.add he)

theorem joint_orthogonal [DecidableEq I] {J : CBlock I} (ho : Jᵀ * J = 1) :
    (jointForm J J)ᵀ * jointForm J J = 1 := by
  simp only [jointForm,fromBlocks_transpose,transpose_zero,
    fromBlocks_multiply,zero_mul,mul_zero,add_zero,zero_add,ho,fromBlocks_one]

theorem originalJ_orthogonal (n : ℕ) [NeZero n] :
    (originalJ n)ᵀ * originalJ n = 1 := by
  rw [originalJ_skew,neg_mul,originalJ_sq,neg_neg]

theorem jointJ_bar (n : ℕ) [NeZero n] : barBlock (jointJ n) = jointJ n := by
  rw [jointJ,jointForm,barBlocks,originalJ_bar]
  have hz : barBlock (0 : Op n) = 0 := by ext; simp [barBlock]
  rw [hz]

end XuGap

#print axioms XuGap.barBlocks
#print axioms XuGap.respectsJ.blocks
#print axioms XuGap.joint_det_one
#print axioms XuGap.pairShape.real
#print axioms XuGap.joint_orthogonal
#print axioms XuGap.originalJ_orthogonal
#print axioms XuGap.jointJ_bar
