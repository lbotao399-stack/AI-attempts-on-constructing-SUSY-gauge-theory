import XuGap.QuaternionSquare
import XuGap.ChiralPhase

/-!
# Physical probes in the centered integral and their partners
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*}

def centeredRow (u : I → ℂ) := Sum.elim u u

theorem centered_partner [Fintype I] (J : CBlock I) (u : I → ℂ) :
    partner (jointForm J J) (centeredRow u) = centeredRow (partner J u) := by
  have hl : star (centeredRow u) ∘ Sum.inl = star u := rfl
  have hr : star (centeredRow u) ∘ Sum.inr = star u := rfl
  rw [partner,jointForm,vecMul_fromBlocks,hl,hr,vecMul_zero,add_zero,zero_add]
  rfl

theorem centered_neg (u : I → ℂ) : centeredRow (-u) = -centeredRow u := by
  funext i
  cases i <;> rfl

variable {n : ℕ} [NeZero n]

def physicalProbe (x : PairLabel n) : ReplicaProbe (Slot n ⊕ Slot n) :=
  (centeredRow x.row, centeredRow x.mate)

theorem physicalProbe_first (x : PairLabel n) :
    partner (jointJ n) (physicalProbe x).1 = (physicalProbe x).2 :=
  centered_partner _ _

theorem physicalProbe_second (x : PairLabel n) :
    partner (jointJ n) (physicalProbe x).2 = -(physicalProbe x).1 := by
  simp only [jointJ,physicalProbe,PairLabel.mate,centered_partner,
    partner_twice (originalJ_bar n) (originalJ_sq n),centered_neg]

theorem physicalProbe_rows (l : List (PairLabel n)) :
    probeRows physicalProbe l = (pairRows l).mapRow centeredRow := by
  induction l with
  | nil =>
    simp only [pairRows,probeRows,blankWord,TestWord.mapRow]
    congr 1
    ext i
    exact Fin.elim0 i
  | cons x l ih =>
    rw [probeRows,pairRows,ih]
    simp only [TestWord.mapRow,TestWord.attach,physicalProbe]
    congr 1
    exact (jointRows_two (pairRows l).rows (pairRows l).rows x.row x.mate x.row x.mate).symm

theorem physicalProbe_value (D : Op n) (c : ℂ) (l : List (PairLabel n)) :
    probeValue (jointOrder (slotOrder n)) physicalProbe c (pairPencil charge D 0) l =
      c^l.length * pairedIntegral D 0 (pairRows l).rows := by
  rw [probeValue,physicalProbe_rows]
  rfl

end XuGap

#print axioms XuGap.centered_partner
#print axioms XuGap.centered_neg
#print axioms XuGap.physicalProbe_first
#print axioms XuGap.physicalProbe_second
#print axioms XuGap.physicalProbe_rows
#print axioms XuGap.physicalProbe_value
