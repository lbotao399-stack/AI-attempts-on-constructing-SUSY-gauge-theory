import LatticeSymm.Intertwine

/-! Generators for the actual renormalization coefficients. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

namespace LatticeSymm

theorem field_four {ρ σ : Fin 4} (h : ρ ≠ σ) (F : Fam) :
    fquarter ρ σ (fquarter ρ σ (fquarter ρ σ (fquarter ρ σ F))) = fpar F := by
  funext i N
  ext1 ds
  have e : sign ρ (ds.map (Equiv.swap ρ σ)) = sign σ ds := by
    rw [Equiv.swap_comm]
    exact sign_swap σ ρ ds
  simp only [turned_coefficient, e, map_swap_swap, map_smul, smul_smul, quarter_four h, fpar_apply]
  rw [show sign ρ ds * (sign σ ds * (sign ρ ds * sign σ ds)) = 1 by
    rw [mul_left_comm (sign σ ds), ← mul_assoc, Symmetry.sign_sq, Symmetry.sign_sq, one_mul], one_smul]

theorem label_onto {ρ σ : Fin 4} (h : ρ ≠ σ) : Function.Surjective (lquarter ρ σ) := by
  intro V
  exact ⟨lquarter ρ σ (lquarter ρ σ (lquarter ρ σ (lpar V))), (lquarter_four h _).trans (lpar_lpar V)⟩

variable {M : Label →ₗ[ℂ] Fam} {ρ σ : Fin 4}

/-- One lifted quarter turn is enough for parity. -/
theorem parity_of_turn (h : ρ ≠ σ)
    (t : ∀ V, M (lquarter ρ σ V) = fquarter ρ σ (M V)) (V : Label) :
    M (lpar V) = fpar (M V) := by
  rw [← lquarter_four h V, t, t, t, t, field_four h]

/-- The reflection generator can be chosen on any one axis. -/
theorem carry_reflection (h : ρ ≠ σ)
    (t : ∀ V, M (lquarter ρ σ V) = fquarter ρ σ (M V))
    (r : ∀ V, M (lrefl ρ V) = frefl ρ (M V)) (V : Label) :
    M (lrefl σ V) = frefl σ (M V) := by
  obtain ⟨W, rfl⟩ := label_onto h V
  rw [← label_intertwine h, t, r, field_intertwine h, t]

/-- Only three time planes and one time reflection are needed to obtain
the entire original `OneMap.Covariant`, on every lattice. -/
theorem time_planes {tr : Trajectory} (R : Renormalization tr)
    (turns : ∀ σ, (3 : Fin 4) ≠ σ → ∀ V, fam R (lquarter 3 σ V) = fquarter 3 σ (fam R V))
    (time : ∀ V, fam R (lrefl 3 V) = frefl 3 (fam R V)) : Covariant R where
  par := parity_of_turn (by decide : (3 : Fin 4) ≠ 0) (turns 0 (by decide))
  refl σ := by
    by_cases h : (3 : Fin 4) = σ
    · subst σ; exact time
    · exact carry_reflection h (turns σ h) time

end LatticeSymm

#print axioms LatticeSymm.field_four
#print axioms LatticeSymm.label_onto
#print axioms LatticeSymm.parity_of_turn
#print axioms LatticeSymm.carry_reflection
#print axioms LatticeSymm.time_planes
