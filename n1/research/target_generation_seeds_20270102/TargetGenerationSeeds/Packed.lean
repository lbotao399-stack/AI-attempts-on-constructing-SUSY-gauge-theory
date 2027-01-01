import TargetGenerationSeeds.Differentiate

/-! Algebraic passage from every undifferentiated seed to the entire original space, retaining both signs at every step. Coverage is required only after applying the fitted family. -/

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
open TargetBareSeeds (signed_code live packed piece pieces_eq)
variable {K : Submodule ℂ Bare}
theorem each_path
    (resp : ∀ x y : Bare, (∀ m n, family p N F m n x = family p N F m n y) →
      y ∈ K → x ∈ K)
    (der : ∀ i x, x ∈ K → D i x ∈ K)
    (v : Bare) (e : code [] v ∈ K) (r : TargetBareDifferences.Path) : code r v ∈ K := by
  induction r with
  | nil => exact e
  | cons a r ih =>
    have g := der a.1 _ ih
    apply resp _ _ (fun m n => signed_code p N F m n a r v)
    split
    · exact K.neg_mem g
    · exact g

theorem all_paths
    (resp : ∀ x y : Bare, (∀ m n, family p N F m n x = family p N F m n y) →
      y ∈ K → x ∈ K)
    (der : ∀ i x, x ∈ K → D i x ∈ K) (seed : ∀ v, code [] v ∈ K) (x : Bare) : x ∈ K := by
  refine resp x (packed x (Equiv.refl _) (live x))
    (fun m n => pieces_eq p N F m n x _ _ fun _ h => h) ?_
  exact K.sum_mem fun t _ => each_path resp der _ (seed _) _

def baseLabel (π : X.R →ₗ[ℂ] V) (ι : Bare →ₗ[ℂ] X.R) : Bare →ₗ[ℂ] V :=
  (π.comp ι).comp (code [])

theorem from_primary {a : Words.SmearedLaws W'}
    (m : moves W' D')
    (resp : ∀ x y : Bare, (∀ i n, family p N F i n x = family p N F i n y) →
      π (ι x) - π (ι y) ∈ invisible a)
    (der : ∀ x i, π (ι (D i x)) - D' i (π (ι x)) ∈ invisible a)
    (seed : ∀ x, baseLabel π ι x ∈ reach a D' A)
    (y : Bare) : π (ι y) ∈ reach a D' A := by
  apply all_paths (p := p) (N := N) (F := F)
    (K := (reach a D' A).comap (π.comp ι)) _ _ seed y
  · exact fun _ _ he hy => exchange a (resp _ _ he) hy
  · exact fun i x hx => exchange a (der x i) (derivative a m hx i)

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.each_path
#print axioms TargetGenerationSeeds.all_paths
#print axioms TargetGenerationSeeds.baseLabel
#print axioms TargetGenerationSeeds.from_primary
