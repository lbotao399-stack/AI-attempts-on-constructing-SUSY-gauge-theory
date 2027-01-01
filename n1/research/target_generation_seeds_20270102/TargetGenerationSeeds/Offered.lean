import TargetGenerationSeeds.Groups

/-! A dictionary of fitted columns may use the 26 reference inputs as well. All other inputs retain their assigned order. A finite dictionary for a single column can be empty. -/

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
def offered (G : ℕ → Set Bare) : Set Bare :=
  Set.range (fun l : Index => reference (TargetReconstruction.unit l.val)) ∪ ⋃ i, G i

def fits (F : Seeds) (φ ψ : ℕ → ℕ) (G : ℕ → Set Bare) : Prop :=
  ∀ l : List Letter, ∃ (q : ℕ) (x : Fin q → Bare) (b : ℝ),
    (∀ i, x i ∈ offered G) ∧ occurs (mixtures F) φ ψ (extra l) x (Metric.closedBall 0 b)

theorem in_center (π : X.R →ₗ[ℂ] V) (G : ℕ → Set Bare) (l : Index) :
    center π l ∈ image (send k h π) (rows Y κ G) (order l) :=
  ⟨_,Or.inl ⟨l,rfl,rfl⟩,send_center k h π _⟩

theorem in_group (π : X.R →ₗ[ℂ] V) {i : ℕ} (b : v ∈ G i) :
    baseLabel π ι v ∈ image (send k h π) (rows Y κ G) i :=
  ⟨_,Or.inr ⟨v,b,rfl⟩,send_bare k h π _⟩

theorem available (a : Words.SmearedLaws W')
    (t : ∀ u, π (X.b u) - baseLabel π ι (reference u) ∈ invisible a)
    (b : v ∈ offered G) :
    baseLabel π ι v ∈ reach a D' (image (send k h π) (rows Y κ G)) := by
  rcases b with ⟨l,rfl⟩|b
  · apply exchange a _ (listed a D' (in_center k h π G l))
    rw [← neg_sub]
    exact (invisible a).neg_mem (t _)
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp b
    exact listed a D' (in_group k h π hi)

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.offered
#print axioms TargetGenerationSeeds.fits
#print axioms TargetGenerationSeeds.in_center
#print axioms TargetGenerationSeeds.in_group
#print axioms TargetGenerationSeeds.available
