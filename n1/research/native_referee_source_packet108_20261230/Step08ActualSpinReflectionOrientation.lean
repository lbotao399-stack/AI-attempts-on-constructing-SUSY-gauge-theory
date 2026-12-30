import Paper.Positivity
import Step08ActualSpinLiftBinding
namespace Paper
open Matrix Complex
noncomputable section
/-- Literal author full lattice spin reflection preserves the Pfaffian
orientation, by exact skew congruence and the fixed nonzero charge reference. -/
theorem actual_spin_reflection_orientation (N : ℕ+) (μ : Fin 4) :
    let S := I • (gammaFive * gamma μ)
    let R := onSpin (N:=N) S
    R*R=1 ∧ Rᵀ*onSpin chargeConj*R=onSpin chargeConj ∧ det R=1 := by
  dsimp only
  set S : Matrix (Fin 4) (Fin 4) ℂ := I • (gammaFive * gamma μ)
  have hS : S*S=1 := (actual_author_reflection_quarter_binding μ).1
  have hC : Sᵀ*chargeConj*S=chargeConj := (actual_author_reflection_quarter_binding μ).2.1
  have hR : onSpin (N:=N) S * onSpin S=1 := by
    rw [spin_mul,hS,spin_one]
  have hRC : (onSpin (N:=N) S)ᵀ*onSpin chargeConj*onSpin S=onSpin chargeConj := by
    rw [spin_transpose,spin_mul,spin_mul,hC]
  have hp := pfaffian_congr (pairs N) (onSpin chargeConj) (onSpin (N:=N) S)
  rw [hRC] at hp
  have hz : (det (onSpin (N:=N) S)-1)*pfaffian (pairs N) (onSpin chargeConj)=0 := by
    linear_combination -hp
  exact ⟨hR,hRC,sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right charge_ne)⟩
#print axioms actual_spin_reflection_orientation
end
end Paper
