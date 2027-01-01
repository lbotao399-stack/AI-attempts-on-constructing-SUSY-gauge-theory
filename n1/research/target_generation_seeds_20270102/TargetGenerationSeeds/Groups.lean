import TargetGenerationSeeds.FittedColumns

/-! Take the supplementary fields from a given filtration of bare representatives. Reference columns use the actual target rows. A representative may appear in more than one group. -/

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
def rows (Y : RawArray p N Z) (κ : Bare →ₗ[ℂ] Y.R) (G : ℕ → Set Bare) (i : ℕ) : Set Y.R :=
  {y | ∃ l : Index, order l = i ∧ Y.b (TargetReconstruction.unit l.val) = y} ∪ κ '' G i

def first (π : X.R →ₗ[ℂ] V) (ι : Bare →ₗ[ℂ] X.R)
    (G : ℕ → Set Bare) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (center π) ∪ baseLabel π ι '' (⋃ i < 10, G i))

theorem first_rows (π : X.R →ₗ[ℂ] V) (G : ℕ → Set Bare) :
    (lowerSpan (rows Y κ G) 10).map (send k h π) = first π ι G := by
  rw [lowerSpan, Submodule.map_span,first]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨_,⟨i,hi,(⟨l,_,rfl⟩|⟨x,hx,rfl⟩)⟩,rfl⟩
    · rw [send_center]
      exact Or.inl ⟨l,rfl⟩
    · rw [send_bare]
      exact Or.inr ⟨x,⟨i,hi,hx⟩,rfl⟩
  · rintro (⟨l,rfl⟩|⟨x,⟨i,hi,hx⟩,rfl⟩)
    · exact ⟨_,⟨order l,low l,Or.inl ⟨l,rfl,rfl⟩⟩,send_center k h π _⟩
    · exact ⟨_,⟨i,hi,Or.inr ⟨x,hx,rfl⟩⟩,send_bare k h π _⟩

theorem roster_eq (Y : RawArray p N Z) (κ : Bare →ₗ[ℂ] Y.R)
    (J : Set (List Letter)) (r : List Letter → ℕ) :
    roster Y κ J r = rows Y κ (fun i => extra '' {l ∈ J | r l = i}) := by
  funext i
  ext x
  simp only [roster,rows,Set.image_image,Set.mem_union,Set.mem_setOf_eq,Set.mem_image]
  simp [and_assoc]

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.rows
#print axioms TargetGenerationSeeds.first
#print axioms TargetGenerationSeeds.first_rows
#print axioms TargetGenerationSeeds.roster_eq
