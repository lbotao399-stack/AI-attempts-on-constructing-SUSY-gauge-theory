import SectorGap.JetAxis

/-!
# Commutation with the actual reflection and quarter turns

The whole closest-lift map commutes with both actions, including
conjugation and reversal of the free products in a reflection.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry Recon.Quarter
open XuGap.ActualFiniteSU2OverlapU01
namespace SectorGap.LocalOrder.Jets

theorem stable_refl (μ : Fin 4) : Stable (refl μ) := by
  have a : LetterAction (refl μ) true (Equiv.refl _) := by
    refine ⟨refl_one μ,refl_mul μ,fun p => ?_⟩
    rw [refl_axis]
    exact axis_extent _ _ _ _
  refine a.stable ?_ (fun z => rfl) (fun _ h => refl_zero μ h)
  intro p q
  rw [refl_axis,refl_axis]
  exact axis_rows _ _ (reflected_rows μ) _ _

theorem stable_quarter {ρ σ : Fin 4} (h : ρ ≠ σ) :
    Stable (quarter ρ σ).toLinearMap := by
  have a : LetterAction (quarter ρ σ).toLinearMap false (Equiv.swap ρ σ) := by
    refine ⟨map_one (quarter ρ σ),map_mul (quarter ρ σ),fun p => ?_⟩
    rw [AlgHom.toLinearMap_apply,quarter_axis]
    exact axis_extent _ _ _ _
  refine a.stable ?_ (fun z => rfl) (fun _ t => quarter_zero ρ σ t)
  intro p q
  rw [AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,quarter_axis,quarter_axis]
  exact axis_rows _ _ (quarter_rows h) _ _

theorem best_refl (μ : Fin 4) (P : Raw) : best (refl μ P) = refl μ (best P) :=
  (stable_refl μ).commute P

theorem best_quarter {ρ σ : Fin 4} (h : ρ ≠ σ) (P : Raw) :
    best (quarter ρ σ P) = quarter ρ σ (best P) :=
  (stable_quarter h).commute P

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.stable_refl
#print axioms SectorGap.LocalOrder.Jets.stable_quarter
#print axioms SectorGap.LocalOrder.Jets.best_refl
#print axioms SectorGap.LocalOrder.Jets.best_quarter
