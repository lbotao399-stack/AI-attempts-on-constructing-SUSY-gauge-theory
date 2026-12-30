import RkData

/-! Equality in the nested-kernel argument after a scale-dependent change of basis. -/
noncomputable section
open Module
namespace SectorRank
variable {V Q W Y : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Y] [Module ℂ Y]

theorem kernel_sandwich (π : V →ₗ[ℂ] Q) (φ : Q →ₗ[ℂ] W) (I : V ≃ₗ[ℂ] V)
    (G : V →ₗ[ℂ] Y)
    (h : LinearMap.ker ((φ.comp π).comp I.toLinearMap) ≤ LinearMap.ker G)
    (cap : finrank ℂ (LinearMap.ker G) ≤ finrank ℂ (LinearMap.ker π)) :
    LinearMap.ker (π.comp I.toLinearMap) = LinearMap.ker ((φ.comp π).comp I.toLinearMap) ∧
    LinearMap.ker ((φ.comp π).comp I.toLinearMap) = LinearMap.ker G := by
  have sub : LinearMap.ker (π.comp I.toLinearMap) ≤
      LinearMap.ker ((φ.comp π).comp I.toLinearMap) := by
    intro v hv
    change π (I v) = 0 at hv
    change φ (π (I v)) = 0
    rw [hv, map_zero]
  have dim : finrank ℂ (LinearMap.ker (π.comp I.toLinearMap)) =
      finrank ℂ (LinearMap.ker π) := by
    rw [LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  rw [← dim] at cap
  exact ⟨Submodule.eq_of_le_of_finrank_le sub ((Submodule.finrank_mono h).trans cap),
    Submodule.eq_of_le_of_finrank_le h (cap.trans (Submodule.finrank_mono sub))⟩

theorem injective_of_kernel (π : V →ₗ[ℂ] Q) (onto : Function.Surjective π)
    (φ : Q →ₗ[ℂ] W) (I : V ≃ₗ[ℂ] V) (G : V →ₗ[ℂ] Y)
    (sharp : ∀ v, φ (π (I v)) = 0 → G v = 0)
    (cap : finrank ℂ (LinearMap.ker G) ≤ finrank ℂ (LinearMap.ker π)) :
    Function.Injective φ := by
  have eq := (kernel_sandwich π φ I G (fun {v} => sharp v) cap).1
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨v,rfl⟩ := onto x
  obtain ⟨w,rfl⟩ := I.surjective v
  have hw : w ∈ LinearMap.ker ((φ.comp π).comp I.toLinearMap) := hx
  rw [← eq] at hw
  exact hw

#print axioms SectorRank.kernel_sandwich
#print axioms SectorRank.injective_of_kernel
end SectorRank
