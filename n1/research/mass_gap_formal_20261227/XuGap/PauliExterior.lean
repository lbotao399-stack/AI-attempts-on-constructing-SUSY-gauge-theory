import XuGap.HookMetric
import XuGap.PauliTranspose

/-!
# Exterior two-forms and their transpositions in lower Cartesian indices
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable (D : SpinSlot → SpinSlot → V) (i j : Fin 4)

def exteriorTwo (D : SpinSlot → SpinSlot → V) := fun x y => D x y - D y x

theorem readTwo_transpose :
    readTwo (fun x y => D y x) i j = readTwo D j i :=
  pauliRead_transpose i j (fun x y => D y x)

theorem readTwo_exterior :
    readTwo (exteriorTwo D) i j = readTwo D i j - readTwo D j i := by
  have e (x) : pauliRead j (exteriorTwo D x) =
      pauliRead j (D x) - pauliRead j (fun y => D y x) :=
    pauliRead_sub j (D x) (fun y => D y x)
  rw [← readTwo_transpose D i j]
  simp only [readTwo,e,pauliRead_sub]

theorem starTwo_exterior :
    starTwo (exteriorTwo D) = exteriorTwo (starTwo D) := by
  funext x y
  simp only [starTwo,exteriorTwo,smul_sub]

theorem starTwo_skew :
    readTwo (starTwo (exteriorTwo D)) i j = -readTwo (starTwo (exteriorTwo D)) j i := by
  rw [starTwo_exterior,readTwo_exterior,readTwo_exterior,neg_sub]

theorem starTwo_diagonal :
    readTwo (starTwo (exteriorTwo D)) i i = 0 := by
  rw [starTwo_exterior,readTwo_exterior,sub_self]

#print axioms XuGap.readTwo_transpose
#print axioms XuGap.readTwo_exterior
#print axioms XuGap.starTwo_exterior
#print axioms XuGap.starTwo_skew
#print axioms XuGap.starTwo_diagonal

end XuGap
