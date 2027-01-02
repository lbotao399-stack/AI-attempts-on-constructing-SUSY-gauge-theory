import LorentzSmear
import ChargeSequence
import CurrentAdjoint

/-! # Difference between the transported and original charge cutoff -/
set_option autoImplicit false
namespace Paper.QuantumTheory
open Matrix
noncomputable section

def tiltedDifference (T : QuantumTheory) (a : Space) (A : SpecialLinearGroup (Fin 2) ℂ)
    (z y : ℂ) (β : Fin 2) (R : ℕ) : T.domain →ₗ[ℂ] T.domain :=
  (∑ μ, (lorentz A⁻¹ 3 μ : ℂ) •
    T.supercurrent z y μ (Fin.castAdd 2 β) (poincareSmear a A (chargeSequence R))) -
    T.currentReg z y (chargeSequence R) β

end
end Paper.QuantumTheory
