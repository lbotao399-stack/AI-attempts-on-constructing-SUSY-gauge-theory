import Recovered.Chart
import XuGap.ActualStationaryReflectedPairReality948

/-! The actual physical anti-linear pairing in the original ordering of the slots. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot spinJ)
open XuGap.ActualStationaryReflectedPair948 XuGap.ActualStationaryReflectedPairReality948
open XuGap.ActualNativeQuaternionicMatrix
variable {n : ℕ}

def mate (i : Slot n) : Slot n :=
  (i.1, (![1,0,3,2] : Fin 4 → Fin 4) i.2.1, i.2.2)

def phase (i : Slot n) : ℂ := (![1,-1,1,-1] : Fin 4 → ℂ) i.2.1

theorem mate_phase (i : Slot n) : mate (mate i) = i ∧ phase (mate i) = -phase i := by
  rcases i with ⟨x,k,c⟩
  fin_cases k <;> simp [mate,phase]

theorem physical_index (i j : Slot n) :
    pairPhysical i j = if mate i = j then phase i else 0 := by
  rcases i with ⟨x,k,c⟩
  rcases j with ⟨y,l,d⟩
  fin_cases k <;> fin_cases l <;> simp [pairPhysical,mate,phase,spinJ]

theorem physical_column (i j : Slot n) :
    pairPhysical i j = if i = mate j then -phase j else 0 := by
  have e : mate i = j ↔ i = mate j := by
    constructor
    · intro h
      rw [← h,(mate_phase i).1]
    intro h
    rw [h,(mate_phase j).1]
  simp only [physical_index,e]
  split
  next h => rw [h,(mate_phase j).2]
  rfl

theorem physical_reality (V : Op n) :
    jReal pairPhysical V ↔
      ∀ i j, V i (mate j) * -phase j = phase i * star (V (mate i) j) := by
  have x (i j : Slot n) : (V * pairPhysical : Op n) i j = V i (mate j) * -phase j := by
    simp [Matrix.mul_apply,physical_column,mul_ite]
  have y (i j : Slot n) : (pairPhysical * V.map star : Op n) i j =
      phase i * star (V (mate i) j) := by
    simp [Matrix.mul_apply,physical_index,ite_mul]
  constructor
  · intro h i j
    rw [← x,← y,h]
  intro h
  ext i j
  rw [x,y,h]

#print axioms XuGap.MagneticGrid.Recovered.mate
#print axioms XuGap.MagneticGrid.Recovered.phase
#print axioms XuGap.MagneticGrid.Recovered.mate_phase
#print axioms XuGap.MagneticGrid.Recovered.physical_index
#print axioms XuGap.MagneticGrid.Recovered.physical_column
#print axioms XuGap.MagneticGrid.Recovered.physical_reality

end XuGap.MagneticGrid.Recovered
end
