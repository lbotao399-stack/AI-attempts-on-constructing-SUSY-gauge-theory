import SeaRoots.Axes
import SeaRoots.Pair

/-! A label records the root site and its open color. Spin, seam signs, endpoints and the internal sites of paths are not part of this label. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows

variable {n : ℕ}

abbrev Label (n : ℕ) := Site n × Fin 3

def twist (t : Label n) : Frames n := fun x => if t.1 = x then axis t.2 else 1

def tone (t i : Label n) : ℂ := if t.1 = i.1 ∧ t.2 ≠ i.2 then -1 else 1

theorem separate {i j : Label n} (h : i ≠ j) :
    ∃ t : Label n, tone t i = -1 ∧ tone t j = 1 := by
  by_cases e : i.1 = j.1
  · have a : j.2 ≠ i.2 := by
      intro hz
      exact h (Prod.ext e hz.symm)
    exact ⟨j,by simp [tone,e,a],by simp [tone]⟩
  obtain ⟨b,hb⟩ := exists_ne i.2
  exact ⟨(i.1,b),by simp [tone,hb],by simp [tone,e]⟩

theorem twist_entry (t : Label n) (x : Site n) (a b : Fin 3) :
    adMatrix (twist t x) a b = tone t (x,a) * (1 : Mat3) a b := by
  by_cases e : t.1 = x
  · by_cases k : t.2 = a <;> simp only [twist,if_pos e,axis_entry,tone] <;> simp [k,e]
  · simp [tone,twist,e,adjoint_one]

variable [NeZero n]

def Rooted (i : Label n) (f : Config n → Row n) : Prop :=
  ∀ (t : Label n) (U : Config n),
    f (gauge (twist t) U) = tone t i • pull (twist t) (f U)

#print axioms XuGap.SeaRoots.Label
#print axioms XuGap.SeaRoots.twist
#print axioms XuGap.SeaRoots.tone
#print axioms XuGap.SeaRoots.separate
#print axioms XuGap.SeaRoots.twist_entry
#print axioms XuGap.SeaRoots.Rooted

end XuGap.SeaRoots
