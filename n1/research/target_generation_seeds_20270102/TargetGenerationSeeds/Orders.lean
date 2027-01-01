import TargetGenerationSeeds.Fitted

/-! Doubled order six for the bilinear and seven for the strength. Supply the filtration of additional fitted columns separately. No word length is used as a physical dimension. -/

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
def order (l : Index) : ℕ :=
  match l.val with
  | .bilinear _ => 6
  | .strength _ _ _ => 7

theorem low (l : Index) : order l < 10 := by
  unfold order
  cases l.val <;> norm_num

def roster (Y : RawArray p N Z) (κ : Bare →ₗ[ℂ] Y.R) (J : Set (List Letter))
    (r : List Letter → ℕ) (i : ℕ) : Set Y.R :=
  {x | (∃ l : Index, order l = i ∧ Y.b (TargetReconstruction.unit l.val) = x) ∨
       (∃ l ∈ J, r l = i ∧ κ (extra l) = x)}

def below (J : Set (List Letter)) (r : List Letter → ℕ) : Set (List Letter) :=
  {l ∈ J | r l < 10}

theorem all_rows (Y : RawArray p N Z) (κ : Bare →ₗ[ℂ] Y.R) (J : Set (List Letter))
    (r : List Letter → ℕ) : (⋃ i, roster Y κ J r i) = rawList Y κ J := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,(⟨l,_,rfl⟩|⟨l,e,_,rfl⟩)⟩
    · exact Or.inl ⟨l,rfl⟩
    · exact Or.inr ⟨l,e,rfl⟩
  · rintro (⟨l,rfl⟩|⟨l,e,rfl⟩)
    · exact ⟨order l,Or.inl ⟨l,rfl,rfl⟩⟩
    · exact ⟨r l,Or.inr ⟨l,e,rfl,rfl⟩⟩

theorem low_rows (Y : RawArray p N Z) (κ : Bare →ₗ[ℂ] Y.R) (J : Set (List Letter))
    (r : List Letter → ℕ) :
    (⋃ i < 10, roster Y κ J r i) = rawList Y κ (below J r) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi,(⟨l,_,rfl⟩|⟨l,e,rfl,rfl⟩)⟩
    · exact Or.inl ⟨l,rfl⟩
    · exact Or.inr ⟨l,⟨e,hi⟩,rfl⟩
  · rintro (⟨l,rfl⟩|⟨l,⟨e,lt⟩,rfl⟩)
    · exact ⟨order l,low l,Or.inl ⟨l,rfl,rfl⟩⟩
    · exact ⟨r l,lt,Or.inr ⟨l,e,rfl,rfl⟩⟩

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.order
#print axioms TargetGenerationSeeds.low
#print axioms TargetGenerationSeeds.roster
#print axioms TargetGenerationSeeds.below
#print axioms TargetGenerationSeeds.all_rows
#print axioms TargetGenerationSeeds.low_rows
