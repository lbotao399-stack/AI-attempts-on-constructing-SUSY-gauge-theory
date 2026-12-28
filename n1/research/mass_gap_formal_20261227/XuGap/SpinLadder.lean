import XuGap.SpinPowers

/-!
# The two ladder matrices and the Cartan in homogeneous coordinates

These formulas act on the components of a tensor. At either endpoint
the clamped neighbor is multiplied by zero.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {m n : ℕ} {u d a : WeylPair}

abbrev BiSpin (m n : ℕ) := SpinSlots (m+1) (n+1)

def stepHigher (i : Fin (m+1)) : Fin (m+1) := ⟨min (i.val+1) m,by omega⟩
def stepLower (i : Fin (m+1)) : Fin (m+1) := ⟨i.val-1,by omega⟩

def spinLevel (m : ℕ) (i : Fin (m+1)) : ℂ := (m:ℂ)/2 - i.val

def spinCasimir (m : ℕ) : ℂ := ((m:ℂ)/2)*((m:ℂ)/2+1)

def slotRaise (m n : ℕ) : Module.End ℂ (BiSpin m n) where
  toFun x i := ((m:ℂ)-i.1.val) * x (stepHigher i.1,i.2)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp; ring

def slotLower (m n : ℕ) : Module.End ℂ (BiSpin m n) where
  toFun x i := (i.1.val:ℂ) * x (stepLower i.1,i.2)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp; ring

def slotCartan (m n : ℕ) : Module.End ℂ (BiSpin m n) where
  toFun x i := spinLevel m i.1 * x i
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp; ring

theorem spinCasimir_zero (m : ℕ) : spinCasimir m = 0 ↔ m = 0 := by
  have a : (m:ℂ)/2+1 ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (show (m:ℝ)/2+1 ≠ 0 by positivity)
  simp [spinCasimir,a]

theorem spinLevel_zero (i : Fin (0+1)) : spinLevel 0 i = 0 := by
  simp [spinLevel,show i.val = 0 by omega]

theorem slotCartan_zero (n : ℕ) : slotCartan 0 n = 0 := by
  ext
  simp [slotCartan,spinLevel_zero]

#print axioms XuGap.spinCasimir_zero
#print axioms XuGap.spinLevel_zero
#print axioms XuGap.slotCartan_zero

end XuGap
