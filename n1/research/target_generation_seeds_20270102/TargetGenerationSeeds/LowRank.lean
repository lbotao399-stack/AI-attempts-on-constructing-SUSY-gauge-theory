import TargetGenerationSeeds.Fixed

/-! The low groups may be whole finite-dimensional spaces. Only the ranks of their combined span and of its image matter. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetBareDifferences
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
variable {F : Seeds} {A : ℕ → Set V} {M : Submodule ℂ V} {L : Bare →ₗ[ℂ] V}
  {s : V →ₗ[ℂ] TargetBareDifferences.Pair} {D' : Fin 4 → V →ₗ[ℂ] V}
open TargetBareClover (reference project maps project_range project_idem)
open TargetLabelMotion (Index reduce remainder)
variable {K : Submodule ℂ V} {a : Words.SmearedLaws W'}
open TargetBareClover (orbit complete mixtures allowed)
variable {J : Set (List Letter)}
open TargetBareTransport (words)
open TargetBareSeeds (embedSeed embed_bare embed_target embedded_adjoint seed_limit pull)
variable {Y : RawArray p N Z} {κ : Bare →ₗ[ℂ] Y.R}
  {B : ℕ → Set Y.R} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
variable (k : IsBare Y (mixtures F) κ) (h : IsBare X (family p N F) ι)
variable {I : Type} [Fintype I] {v : Bare} {x : I → Bare} {C0 : Set (I → ℂ)} {U : Set Bare}
variable {G : ℕ → Set Bare}
def lowSpan (G : ℕ → Set Bare) : Submodule ℂ Bare :=
  Submodule.span ℂ (⋃ i < 10, G i)

theorem finite_low (e : ∀ i < 10, FiniteDimensional ℂ (Submodule.span ℂ (G i))) :
    FiniteDimensional ℂ (lowSpan G) := by
  have b : (⋃ i < 10, G i) = ⋃ i : Fin 10, G i := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,u,hx⟩ => ⟨⟨i,u⟩,hx⟩,fun ⟨i,hx⟩ => ⟨i.val,i.isLt,hx⟩⟩
  rw [lowSpan,b,Submodule.span_iUnion,← Submodule.fg_iff_finiteDimensional]
  exact Submodule.fg_iSup _ fun i => (Submodule.fg_iff_finiteDimensional _).mpr (e i i.isLt)

theorem first_rank (π : X.R →ₗ[ℂ] V) (ι : Bare →ₗ[ℂ] X.R)
    (e : FiniteDimensional ℂ (lowSpan G)) :
    FiniteDimensional ℂ (first π ι G) ∧
      Module.finrank ℂ (first π ι G) ≤ 26 + Module.finrank ℂ (lowSpan G) := by
  let U := Submodule.span ℂ (Set.range (center π))
  let R := (lowSpan G).map (baseLabel π ι)
  have u : U.FG := Submodule.fg_span (Set.finite_range _)
  have r : R.FG := Submodule.FG.map _ ((Submodule.fg_iff_finiteDimensional _).mpr e)
  have a : first π ι G = U ⊔ R := by
    rw [first,Submodule.span_union,← Submodule.map_span]
    rfl
  haveI : FiniteDimensional ℂ U := (Submodule.fg_iff_finiteDimensional _).mp u
  haveI : FiniteDimensional ℂ R := (Submodule.fg_iff_finiteDimensional _).mp r
  rw [a]
  refine ⟨(Submodule.fg_iff_finiteDimensional _).mp (u.sup r),?_⟩
  apply (Nat.le_add_right _ (Module.finrank ℂ ↥(U ⊓ R))).trans
  rw [Submodule.finrank_sup_add_finrank_inf_eq]
  refine Nat.add_le_add ?_ (Submodule.finrank_map_le _ _)
  classical
  apply (finrank_span_le_card (R := ℂ) (Set.range (center π))).trans
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le _).trans TargetLabelMotion.count.le

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.lowSpan
#print axioms TargetGenerationSeeds.finite_low
#print axioms TargetGenerationSeeds.first_rank
