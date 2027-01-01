import Mathlib

namespace XuGap.MagneticSpin947
noncomputable section

abbrev Spin := EuclideanSpace ℂ (Fin 4)
local notation "⟪" x ", " y "⟫" => @inner ℂ Spin _ x y

def g1 (v : Spin) : Spin := !₂[v 2, v 3, v 0, v 1]
def g2 (v : Spin) : Spin := !₂[-Complex.I*v 2, -Complex.I*v 3, Complex.I*v 0, Complex.I*v 1]
def g3 (v : Spin) : Spin := !₂[v 1, v 0, -v 3, -v 2]
def g4 (v : Spin) : Spin := !₂[-Complex.I*v 1, Complex.I*v 0, Complex.I*v 3, -Complex.I*v 2]

def spinJ (v : Spin) : Spin := !₂[star (v 3), -star (v 2), star (v 1), -star (v 0)]

/-- The native gamma₂ gamma₄ times ordinary complex conjugation map. -/
theorem spinJ_gamma_product (v : Spin) :
    spinJ v = g2 (g4 (!₂[star (v 0),star (v 1),star (v 2),star (v 3)])) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spinJ,g2,g4,Complex.I_mul_I,←mul_assoc]

theorem spinJ_sq (v : Spin) : spinJ (spinJ v) = -v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spinJ]

theorem spinJ_inner (v w : Spin) :
    ⟪spinJ v, spinJ w⟫ = star ⟪v,w⟫ := by
  simp [PiLp.inner_apply, RCLike.inner_apply', Fin.sum_univ_four, spinJ]
  ring

theorem spinJ_g1 (v : Spin) : spinJ (g1 v) = g1 (spinJ v) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spinJ,g1]

theorem spinJ_g2 (v : Spin) : spinJ (g2 v) = g2 (spinJ v) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spinJ,g2] 

theorem spinJ_g3 (v : Spin) : spinJ (g3 v) = g3 (spinJ v) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spinJ,g3]

theorem spinJ_g4 (v : Spin) : spinJ (g4 v) = g4 (spinJ v) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spinJ,g4]

/-- Chirality with the literal product convention; reversing its overall
sign does not change the commutation. -/
def chirality (v : Spin) : Spin := g1 (g2 (g3 (g4 v)))

theorem spinJ_chirality (v : Spin) : spinJ (chirality v) = chirality (spinJ v) := by
  unfold chirality
  rw [spinJ_g1,spinJ_g2,spinJ_g3,spinJ_g4]

theorem spinJ_add (v w : Spin) : spinJ (v+w) = spinJ v + spinJ w := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spinJ] <;> ring

theorem spinJ_smul (c : ℂ) (v : Spin) : spinJ (c • v) = star c • spinJ v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spinJ]

/-- Exact four Clifford generators in the convention used by the Landau
product kernel construction. -/
def gamma : Fin 4 → Spin → Spin := ![g1,g2,g3,g4]

set_option maxHeartbeats 0 in
theorem spin_clifford (i j : Fin 4) (v : Spin) :
    gamma i (gamma j v) + gamma j (gamma i v) =
      if i = j then (2:ℂ) • v else 0 := by
  apply PiLp.ext
  intro k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [gamma,g1,g2,g3,g4,Complex.I_mul_I,←mul_assoc] <;> ring

end
end XuGap.MagneticSpin947

#print axioms XuGap.MagneticSpin947.spinJ_gamma_product
#print axioms XuGap.MagneticSpin947.spinJ_sq
#print axioms XuGap.MagneticSpin947.spinJ_inner
#print axioms XuGap.MagneticSpin947.spinJ_g1
#print axioms XuGap.MagneticSpin947.spinJ_g2
#print axioms XuGap.MagneticSpin947.spinJ_g3
#print axioms XuGap.MagneticSpin947.spinJ_g4
#print axioms XuGap.MagneticSpin947.spinJ_chirality
#print axioms XuGap.MagneticSpin947.spinJ_add
#print axioms XuGap.MagneticSpin947.spinJ_smul
#print axioms XuGap.MagneticSpin947.spin_clifford
