import TargetGenerationSeeds.Seed

/-! One fixed span in the raw fitted array suffices. The finite linear combinations may be chosen separately for each undifferentiated column. -/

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
def rawList (Y : RawArray p N Z) (κ : Bare →ₗ[ℂ] Y.R) (J : Set (List Letter)) : Set Y.R :=
  Set.range (fun l : Index => Y.b (TargetReconstruction.unit l.val)) ∪ (κ ∘ extra) '' J

theorem sent_list (π : X.R →ₗ[ℂ] V) (J : Set (List Letter)) :
    send k h π '' rawList Y κ J = needed π ι J := by
  rw [rawList,Set.image_union,← Set.range_comp,Set.image_image]
  simp only [Function.comp_def,send_center,send_bare,needed]
  rfl

theorem sent_span (a : Words.SmearedLaws W') (π : X.R →ₗ[ℂ] V)
    (b : rawList Y κ J ⊆ Submodule.span ℂ (⋃ i, B i)) :
    needed π ι J ⊆ reach a D' (image (send k h π) B) := by
  rw [← sent_list k h π]
  rintro _ ⟨x,hx,rfl⟩
  have v : send k h π x ∈ Submodule.map (send k h π) (Submodule.span ℂ (⋃ i, B i)) :=
    ⟨x,b hx,rfl⟩
  rw [Submodule.map_span, Set.image_iUnion] at v
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (⋃ i, send k h π '' B i) ≤
    reach a D' (image (send k h π) B)) v
  intro y hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  exact listed a D' (k := i) hi

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.rawList
#print axioms TargetGenerationSeeds.sent_list
#print axioms TargetGenerationSeeds.sent_span
