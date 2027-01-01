import LatticeSymm.Bispinor
import Recon.Stmt.Quarter

/-! Exact component form of the current law. The vector sign belongs to
the original direction, and the spinor index carries the inverse lift. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory LatticeDag.FieldNodes
open scoped Matrix

namespace LatticeSymm

variable {ρ σ : Fin 4} {κ : SL2 × SL2}

theorem unturn (h : ρ ≠ σ) (l : IsLift ρ σ κ) (ν : Fin 4) :
    (κ.1⁻¹).1 * tm (Equiv.swap ρ σ ν + 1) * (κ.2⁻¹).1ᵀ =
    (dirSign σ ν : ℂ) • tm (ν + 1) := by
  have inv (A : SL2) : (A⁻¹).1 * A.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  have e := congrArg (fun X => (κ.1⁻¹).1 * X * (κ.2⁻¹).1ᵀ) (lift_turn h l ν)
  dsimp only at e
  rw [← mul_assoc, ← mul_assoc, inv, one_mul, mul_assoc, ← Matrix.transpose_mul, inv,
    Matrix.transpose_one, mul_one, mul_smul_comm, smul_mul_assoc] at e
  rw [e, smul_smul, ← Complex.ofReal_mul, dirSign_sq, Complex.ofReal_one, one_smul]

variable {L : Type} [AddCommGroup L] [Module ℂ L]

theorem move_indices (h : ρ ≠ σ) (l : IsLift ρ σ κ) (J : Fin 4 → Fin 2 → L) (γ i j : Fin 2) :
    (∑ c, ∑ d, ∑ α, ((κ.1⁻¹).1 i c * (κ.2⁻¹).1 j d * (κ.1⁻¹).1 γ α) •
      ∑ μ, tm μ c d • J μ α) =
    ∑ ν, tm (ν + 1) i j • ((dirSign σ ν : ℂ) •
      ∑ α, (κ.1⁻¹).1 γ α • J (Equiv.swap ρ σ ν + 1) α) := by
  rw [unpack, ← Equiv.sum_comp ((Equiv.swap ρ σ).trans (Equiv.addRight (1 : Fin 4)))]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [Equiv.trans_apply, Equiv.coe_addRight, unturn h l, Matrix.smul_apply, smul_eq_mul,
    smul_smul, mul_comm]

theorem component_law (n : Names) :
    QuarterCurrent n ↔ ∀ ρ σ, ρ ≠ σ → ∀ κ, IsLift ρ σ κ → ∀ ν γ,
      lquarter ρ σ (n.J (ν + 1) γ) = (dirSign σ ν : ℂ) •
        ∑ α, (κ.1⁻¹).1 γ α • n.J (Equiv.swap ρ σ ν + 1) α := by
  constructor
  · intro g ρ σ h κ l ν γ
    refine lattice_components (X := fun ξ => lquarter ρ σ (n.J (ξ + 1) γ))
      (Y := fun ξ => (dirSign σ ξ : ℂ) • ∑ α, (κ.1⁻¹).1 γ α • n.J (Equiv.swap ρ σ ξ + 1) α)
      (fun i j => ?_) ν
    have t := (g ρ σ h κ l γ i j).trans (move_indices h l n.J γ i j)
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 4))] at t
    exact t
  · intro g ρ σ h κ l γ i j
    rw [move_indices h l, ← Equiv.sum_comp (Equiv.addRight (1 : Fin 4))]
    exact Finset.sum_congr rfl fun ν _ => congrArg (fun x => tm (ν + 1) i j • x) (g ρ σ h κ l ν γ)

end LatticeSymm

#print axioms LatticeSymm.unturn
#print axioms LatticeSymm.move_indices
#print axioms LatticeSymm.component_law
