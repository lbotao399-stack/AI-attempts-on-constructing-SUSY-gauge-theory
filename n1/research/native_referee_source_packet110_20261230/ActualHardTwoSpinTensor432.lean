import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Complex.Basic
noncomputable section
namespace ActualHardTwoSpinTensor432
open Matrix
open scoped Kronecker
abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ
abbrev Color := Matrix (Fin 3) (Fin 3) ℂ

/-- Original #2089 Spin.exit_spin and rotate_unit imply this actual
signed normal-hop identity, before adding physical color transport. -/
theorem spin_cancel (R P H : Spin) (s : ℂ)
    (hR : Rᴴ*R=1) (hH : s • H=-(R*P)) :
    Rᴴ*(s • H)=-P := by
  rw [hH,mul_neg,←mul_assoc,hR,one_mul]

theorem actual_spin_color_cancel (R P H : Spin) (s : ℂ)
    (hR : Rᴴ*R=1) (hH : s • H=-(R*P))
    (hP : Pᴴ=P) (hP2 : P*P=P) (Tx Ty : Color) :
    (Rᴴ ⊗ₖ (1:Color)) * ((s • H) ⊗ₖ (Ty*Txᴴ)) =
      -((P ⊗ₖ Ty)*(P ⊗ₖ Tx)ᴴ) := by
  rw [←mul_kronecker_mul,spin_cancel R P H s hR hH,one_mul,
    conjTranspose_kronecker,←mul_kronecker_mul,hP,hP2]
  ext i j
  simp [Matrix.kroneckerMap]

/-- Actual wrap transport is B_y† B_x, so the input half-column is
B_x†, not B_x. The native high-to-low reflected block uses this order. -/
theorem actual_wrap_spin_color_cancel (R P H : Spin) (s : ℂ)
    (hR : Rᴴ*R=1) (hH : s • H=-(R*P))
    (hP : Pᴴ=P) (hP2 : P*P=P) (Bx By : Color) :
    (Rᴴ ⊗ₖ (1:Color)) * ((s • H) ⊗ₖ (Byᴴ*Bx)) =
      -((P ⊗ₖ Byᴴ)*(P ⊗ₖ Bxᴴ)ᴴ) := by
  have h := actual_spin_color_cancel R P H s hR hH hP hP2 Bxᴴ Byᴴ
  rw [conjTranspose_conjTranspose] at h
  exact h
#print axioms spin_cancel
#print axioms actual_spin_color_cancel
#print axioms actual_wrap_spin_color_cancel
end ActualHardTwoSpinTensor432
