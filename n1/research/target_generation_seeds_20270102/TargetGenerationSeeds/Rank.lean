import TargetGenerationSeeds.Orders

/-! The rank bound counts the two antisymmetric bilinears and the 24 oriented strengths once. Only further rows below five contribute to the additional term. -/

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
variable {r : List Letter → ℕ}
def initial (π : X.R →ₗ[ℂ] V) (ι : Bare →ₗ[ℂ] X.R)
    (J : Set (List Letter)) (r : List Letter → ℕ) : Submodule ℂ V :=
  Submodule.span ℂ (needed π ι (below J r))

theorem low_space (π : X.R →ₗ[ℂ] V) (J : Set (List Letter)) (r : List Letter → ℕ) :
    (lowerSpan (roster Y κ J r) 10).map (send k h π) = initial π ι J r := by
  rw [lowerSpan,low_rows,Submodule.map_span,sent_list,initial]

theorem rank (π : X.R →ₗ[ℂ] V) (ι : Bare →ₗ[ℂ] X.R) (e : (below J r).Finite) :
    FiniteDimensional ℂ (initial π ι J r) ∧
      Module.finrank ℂ (initial π ι J r) ≤ 26 + (below J r).ncard := by
  have t : (needed π ι (below J r)).Finite :=
    (Set.finite_range _).union (e.image _)
  refine ⟨Module.Finite.span_of_finite ℂ t,?_⟩
  letI := t.fintype
  apply (finrank_span_le_card (R := ℂ) (needed π ι (below J r))).trans
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ (Set.ncard_image_le e))
  rw [← Set.image_univ]
  apply (Set.ncard_image_le (Set.finite_univ : (Set.univ : Set Index).Finite)).trans
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,TargetLabelMotion.count]

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.initial
#print axioms TargetGenerationSeeds.low_space
#print axioms TargetGenerationSeeds.rank
