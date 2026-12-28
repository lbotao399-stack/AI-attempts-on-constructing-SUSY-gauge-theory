import XuGap.PairTrace
import XuGap.JointReal

/-!
# A real orientation for the doubled pencil
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : ℕ}

theorem pairTrace_real (o : I ≃ Fin N) (hn : 0 < N) {C D Z J : CBlock I}
    (hb : barBlock (jointForm J J) = jointForm J J)
    (ho : Jᵀ * J = 1) (hd : J.det = 1)
    (ha : respectsJ (jointForm J J) (pairPencil C D Z)) :
    conj (pairTrace o C D Z) = pairTrace o C D Z := by
  rw [pairTrace,slotWord_conj _ (by omega) hb (joint_orthogonal ho) (joint_det_one hd) ha]
  have hz : (0 : Matrix (Fin 0) (I ⊕ I) ℂ).map conj = 0 := by ext i; exact Fin.elim0 i
  rw [hz,Matrix.zero_mul]

variable {n : ℕ} [NeZero n] {D Z : Op n}

def gaugedPair (D Z : Op n) := pairTrace (slotOrder n) charge D Z

theorem pairShape.real_trace (hd : pairShape D) (hz : pairShape Z) :
    conj (gaugedPair D Z) = gaugedPair D Z :=
  pairTrace_real (slotOrder n) (slotCount_pos n)
    (jointJ_bar n) (originalJ_orthogonal n) (originalJ_det n) (hd.real hz)

theorem pairShape.trace_ne (hd : pairShape D) (hz : pairShape Z) (hi : pairInjective D Z) :
    gaugedPair D Z ≠ 0 :=
  pairTrace_ne (slotOrder n) (slotCount_pos n) (hd.skew hz)
    (tuple_charge_orthogonal n) hi

theorem gaugedPair_unit (r : ActualU1FiniteRegulator) :
    gaugedPair (1 : Op r.geometry.n) 0 = 1 :=
  pairTrace_unit (slotOrder r.geometry.n) (slotCount_pos _) (originalSlots_halves _) charge
    (original_charge_skew _) (original_charge_word r) (original_auxiliary_unit r)

end XuGap

#print axioms XuGap.pairTrace_real
#print axioms XuGap.pairShape.real_trace
#print axioms XuGap.pairShape.trace_ne
#print axioms XuGap.gaugedPair_unit
