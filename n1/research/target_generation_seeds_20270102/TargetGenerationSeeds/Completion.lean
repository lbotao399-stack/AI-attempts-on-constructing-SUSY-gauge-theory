import TargetGenerationSeeds.Compression

/-! Completing with arbitrary valid fitted center columns cannot perturb the supplementary monomials. This is a site identity on the original sequence, including early cutoffs. -/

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
open TargetBareClover (orbit_fixed orbit_allowed complete_allowed away on_columns)
variable {f : Fits}
def fill (F : Seeds) (f : Fits) : Seeds :=
  fun m n => complete (orbit (F m n)) (f m n)

theorem fixed_fit (hf : valid f) (m n : ℕ) :
    orbit (fill F f m n) = fill F f m n :=
  orbit_fixed (complete_allowed (orbit_allowed _) (hf m n).1 (hf m n).2)

theorem actual_fit (hf : valid f) (m n : ℕ) (u : Field → ℂ) :
    mixtures (fill F f) m n (reference u) = f m n u := by
  rw [mixtures,fixed_fit hf]
  exact on_columns _ (hf m n).1 _

theorem unchanged (hf : valid f) (m n : ℕ) (e : project maps v = 0) :
    mixtures (fill F f) m n v = mixtures F m n v := by
  rw [mixtures,fixed_fit hf]
  exact away _ _ e

theorem same_active (F : Seeds) (hf : valid f) : active (fill F f) = active F := by
  ext l
  have e (m n : ℕ) : orbit (fill F f m n) (extra l) = orbit (F m n) (extra l) :=
    unchanged hf m n (off_in _)
  simp only [active,Set.mem_setOf_eq,e]

theorem keep_groups (hf : valid f) (e : ∀ i, project maps (x i) = 0)
    (b : project maps v = 0) :
    occurs (mixtures (fill F f)) φ ψ v x C0 ↔ occurs (mixtures F) φ ψ v x C0 := by
  simp only [occurs,unchanged hf _ _ b,unchanged hf _ _ (e _)]

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.fill
#print axioms TargetGenerationSeeds.fixed_fit
#print axioms TargetGenerationSeeds.actual_fit
#print axioms TargetGenerationSeeds.unchanged
#print axioms TargetGenerationSeeds.same_active
#print axioms TargetGenerationSeeds.keep_groups
