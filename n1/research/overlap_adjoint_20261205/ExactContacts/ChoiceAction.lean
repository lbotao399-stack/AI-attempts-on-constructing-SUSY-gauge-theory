import ExactContacts.Choice

/-! # Equivariance before taking classical classes -/

noncomputable section
open LatticeGap LatticeDag.Symmetry Recon.Quarter LatticeCharacter
open XuGap.ActualFiniteSU2OverlapU01 SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts

theorem choose_color (u : SU2) (P : Raw) : chooseRows (turn u P) = turn u (chooseRows P) := by
  refine choose_action (r := false) (e := Equiv.refl _) ?_ (stable_turn u) P
  refine ⟨map_one (turn u),map_mul (turn u),fun p => ?_⟩
  rw [AlgHom.toLinearMap_apply,Wick.turned]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (extent_atom (by simp [mark,rename]))

theorem choose_quarter {ρ σ : Fin 4} (h : ρ ≠ σ) (P : Raw) :
    chooseRows (quarter ρ σ P) = quarter ρ σ (chooseRows P) := by
  refine choose_action (r := false) (e := Equiv.swap ρ σ) ?_ (stable_quarter h) P
  refine ⟨map_one (quarter ρ σ),map_mul (quarter ρ σ),fun p => ?_⟩
  rw [AlgHom.toLinearMap_apply,quarter_axis]
  exact axis_extent _ _ _ _

theorem choose_mirror (μ : Fin 4) (P : Raw) :
    chooseRows (refl μ P) = refl μ (chooseRows P) := by
  refine choose_action (r := true) (e := Equiv.refl _) ?_ (stable_refl μ) P
  refine ⟨refl_one μ,refl_mul μ,fun p => ?_⟩
  rw [refl_axis]
  exact axis_extent _ _ _ _

theorem choose_chiral (P : Raw) : chooseRows (rawQuarter P) = rawQuarter (chooseRows P) := by
  refine choose_action (r := false) (e := Equiv.refl _) ?_ stable_chiral P
  refine ⟨map_one rawQuarter,map_mul rawQuarter,fun p => ?_⟩
  rw [AlgHom.toLinearMap_apply,rawQuarter_gen]
  exact Submodule.smul_mem _ _ (extent_atom (by simp [mark,rename]))

theorem choose_polynomial {k : ℕ} {P : Raw} (h : P ∈ polyDim k) : chooseRows P ∈ polyDim k :=
  ⟨choose_dim h.1,fun u => (choose_color u P).symm.trans (congrArg _ (h.2 u))⟩

end ExactContacts
