import ChargeLimit.FreeGramAdj

/-! The Majorana matrix for reflection is exactly γ₁ in these coordinates. It exchanges the two output chiralities. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

def mate : Fin 4 → Fin 4 := ![3,2,1,0]
def parity : Fin 4 → ℂ := ![-1,1,1,-1]

lemma mate_side (α : Fin 4) : side (mate α) = !side α := by
  fin_cases α <;> rfl

lemma mate_mate (α : Fin 4) : mate (mate α) = α := by
  fin_cases α <;> rfl

lemma parity_norm (α : Fin 4) : ‖parity α‖ = 1 := by
  fin_cases α <;> simp [parity]

lemma axis_charge : -(chargeConj * gamma 3) = gamma 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chargeConj,gamma,Matrix.cons_val_two,Matrix.cons_val_three]

lemma mate_entry (α β : Fin 4) :
    gamma 1 β α = if β = mate α then parity α else 0 := by
  fin_cases α <;> fin_cases β <;> simp [gamma,mate,parity]

lemma axis_move (i : Fin 4) :
    gamma 1 * gamma i = sign i • ((gamma i)ᵀ * gamma 1) := by
  have h : (gamma i)ᵀ = if i = 0 ∨ i = 2 then -(gamma i) else gamma i := by
    fin_cases i <;> ext r s <;> fin_cases r <;> fin_cases s <;> simp [gamma]
  rw [h]
  fin_cases i
  · erw [skew (by decide : (1:Fin 4) ≠ 0)]
    simp [sign]
  · simp [sign]
  · erw [skew (by decide : (1:Fin 4) ≠ 2)]
    simp [sign]
  · erw [skew (by decide : (1:Fin 4) ≠ 3)]
    simp [sign]

theorem blade_move (d : Cube.Pair) :
    gamma 1 * (blade d)ᴴ = (clock d * clock d) • ((blade d)ᵀ * gamma 1) := by
  rw [blade,Matrix.conjTranspose_mul,adjoint_gamma,adjoint_gamma,Matrix.transpose_mul,
    ← Matrix.mul_assoc,axis_move,Matrix.smul_mul,Matrix.mul_assoc,axis_move,
    Matrix.mul_smul,← Matrix.mul_assoc,smul_smul,mul_comm (sign _),clock_square]

end ChargeLimit.FreeGram
