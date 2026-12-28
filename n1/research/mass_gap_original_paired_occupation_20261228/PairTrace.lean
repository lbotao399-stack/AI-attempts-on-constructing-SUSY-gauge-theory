import XuGap.PairPencil
import XuGap.SourceConjugate

/-!
# Nonvanishing and continuity of the doubled vacuum
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : ℕ} (o : I ≃ Fin N) (hn : 0 < N)

def pairTrace (C D Z : CBlock I) : ℂ :=
  slotWord (jointOrder o) (pairPencil C D Z)
    (0 : Matrix (Fin 0) (I ⊕ I) ℂ)

include hn in
theorem pairTrace_ne {C D Z : CBlock I}
    (ha : (pairPencil C D Z)ᵀ = -pairPencil C D Z)
    (hc : Cᵀ * C = 1) (hi : pairInjective D Z) :
    pairTrace o C D Z ≠ 0 := by
  have hs : N*2 = N+N := by omega
  let e := pairedTail (jointOrder o) hs
  let M := pairPencil C D Z
  have hm : (M.submatrix e e)ᵀ = -(M.submatrix e e) := by
    rw [transpose_submatrix,show Mᵀ = -M from ha]
    rfl
  have h := orderedPf_square (M.submatrix e e) hm
  rw [det_submatrix_equiv_self] at h
  intro hz
  rw [pairTrace,slotWord_empty _ (by omega) hs] at hz
  apply pairPencil_det_ne hc hi
  exact h.symm.trans (by rw [show orderedPf (M.submatrix e e) = 0 from hz]; simp)

include hn in
theorem pairTrace_continuous (C : CBlock I) {D Z : ℝ → CBlock I}
    (hd : Continuous D) (hz : Continuous Z) :
    Continuous (fun t => pairTrace o C (D t) (Z t)) := by
  have hD : Continuous (fun t => C * D t) := continuous_const.mul hd
  have hZ : Continuous (fun t => C * Z t) := continuous_const.mul hz
  have hW : Continuous (fun t => -C + C * Z t) := continuous_const.add hZ
  exact slotWord_continuous (jointOrder o) (by omega)
    ((hD.add hZ).matrix_fromBlocks hZ hZ hW) continuous_const

theorem pairTrace_unit {m : ℕ} (hn' : 0 < N) (hm : m*2 = N)
    (C : CBlock I) (hc : Cᵀ = -C)
    (h1 : slotWord o C (0 : Matrix (Fin 0) I ℂ) = 1)
    (h2 : orderedPf ((-C).submatrix (pairedTail o hm) (pairedTail o hm)) = 1) :
    pairTrace o C 1 0 = 1 := by
  have he := jointWord_decoupled o hn' hm C (-C) hc
    (by rw [transpose_neg,hc]) (0 : Matrix (Fin 0) I ℂ)
  rw [jointWord,h1,h2,one_mul] at he
  rw [pairTrace,pairPencil_zero,mul_one,
    show (0 : Matrix (Fin 0) (I ⊕ I) ℂ) = jointRows
      (0 : Matrix (Fin 0) I ℂ) 0 by ext i; exact Fin.elim0 i]
  exact he

end XuGap

#print axioms XuGap.pairTrace_ne
#print axioms XuGap.pairTrace_continuous
#print axioms XuGap.pairTrace_unit
