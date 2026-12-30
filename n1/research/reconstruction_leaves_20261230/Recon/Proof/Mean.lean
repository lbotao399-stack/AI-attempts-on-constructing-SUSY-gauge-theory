import Recon.Proof.WeightTools

/-!
# Averages over `SU(2)`

`mean`: the average of `ρ A v` over `SU(2)` stays in `v + L`, because functionals see it as an average of numbers. It is fixed by `SU(2)`, so by
`SL(2, ℂ)`, because the matrix elements are polynomials.
-/

noncomputable section

open GoT.WardLib GoT.WardLib.UnitaryMean

namespace Recon.Free

theorem mean : Mean := by
  intro V _ _ ρ P D L _ hD v hv hL
  let τ : SL × SL →* Module.End ℂ V := ρ.comp (MonoidHom.fst SL SL)
  have pol : Reducible.PolRep τ := fun v ℓ => by
    obtain ⟨p, hp⟩ := P v ℓ
    refine ⟨p.rename fun i => (true, i), fun g => ?_⟩
    change ℓ (ρ g.1 v) = _
    rw [hp, MvPolynomial.eval_rename]
    congr 2
  obtain ⟨w, hw, e⟩ := Reducible.mean_vec D (fun g => τ g v) (fun g => hD _ _ hv) (pol v)
  refine ⟨w, hw, ?_, fun A => ?_⟩
  · by_contra hn
    obtain ⟨ℓ, ne, z⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hn inferInstance
    refine ne ?_
    have k (g : SL × SL) : ℓ (τ g v) = ℓ v := by
      rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.mem_bot ℂ).1 (z ▸ Submodule.mem_map_of_mem (hL g.1))
    rw [map_sub, e]
    simp only [k, m_const, sub_self]
  · refine Reducible.ext_dual fun ℓ => ?_
    refine dense GoT.WardProof.UnitaryDense (pol w ℓ) (Pol.const (ℓ w)) (fun h a b => ?_) (A, 1)
    change (ℓ ∘ₗ τ h) w = ℓ w
    rw [e, e]
    refine Eq.trans ?_ (m_left (fun g => ℓ (τ g v)) h a b)
    congr 1; funext x
    beta_reduce
    rw [map_mul]; rfl

example : Mean := mean

end Recon.Free
