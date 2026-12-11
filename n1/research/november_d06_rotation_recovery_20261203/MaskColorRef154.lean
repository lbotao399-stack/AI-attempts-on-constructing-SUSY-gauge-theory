import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace D06MaskColorRef154

abbrev Q := Bool × Bool
def addQ (a b : Q) : Q := (xor a.1 b.1, xor a.2 b.2)
-- basis 1,w with w^2=1+w
def wMul (a : Q) : Q := (a.2, xor a.1 a.2)
def coeff (s : Bool) (a : Q) : Q := if s then addQ (wMul a) a else wMul a
def col (s : Bool) (t a : Q) : Q := addQ t (coeff s a)

-- Summed coordinate parity flips; the weighted sum increases by the axis label.
theorem opposite : ∀ (s : Bool) (t a b : Q),
    col (!s) (addQ t b) a = addQ (col s t a) (addQ a b) := by decide

theorem basal : ∀ (s : Bool) (t c : Q), ∃ a : Q,
  col s t a = c ∧ ∀ b : Q, col s t b = c → b = a := by decide

theorem faces : ∀ (s : Bool) (t a b : Q), a ≠ b →
    [col s t a, col s t b, col (!s) (addQ t a) b, col (!s) (addQ t b) a].Nodup := by decide

theorem packing (links volume : ℕ) (count : 6*links ≤ 6*volume) :
    links ≤ volume := by omega

theorem rarePower :
    (4:ℚ)*(15/16)*(45/8)-4=547/32 ∧ (547:ℚ)/32-11=195/32 := by norm_num

#print axioms opposite
#print axioms basal
#print axioms faces
#print axioms packing
#print axioms rarePower
end D06MaskColorRef154
