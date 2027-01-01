import TargetFree.Covariance

/-! A finite comparison supplies invertibility in the limit. Only the unshifted connected pairs have to converge. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

variable {F G : Tests} {u : Panel → Bare} {v : Labels → Bare}

def seen (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ)
    (β : ℕ → ℕ → ℝ) (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (φ ψ : ℕ → ℕ)
    (F G : Tests) (u : Panel → Bare) (v : Labels → Bare)
    (H : Matrix Panel Panel ℂ) (ε : ℝ) : Prop :=
  ∃ᶠ i in atTop, ∃ᶠ n in atTop, ∃ a b : Panel → ℂ,
    close (subtracted (finiteWord p N c β mix φ ψ (i,n)) id F G u v a b) H ε

theorem common_index {H : Matrix Panel Panel ℂ} {ε : ℝ}
    (good : ∀ D, close D H ε → IsUnit D)
    {P : Matrix Panel Panel ℂ} {l r : Panel → ℂ}
    {C : ℕ × ℕ → Matrix Panel Panel ℂ}
    (limit : ∀ᶠ t in stages, close (cross P l r) (C t) (ε/2))
    (goodAt : ∃ᶠ t in stages, ∃ a b : Panel → ℂ, close (C t + outer a b) H (ε/2)) :
    ∃ a b, IsUnit (corrected P l r a b) := by
  haveI := stages_neBot
  obtain ⟨t,⟨a,b,e⟩,ht⟩ := (goodAt.and_eventually limit).exists
  refine ⟨l-a,r-b,good _ ?_⟩
  rw [← change_means]
  exact close_shift ht e

theorem finite_comparison (h : IsBare X mix ι) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (sep : ∀ i j, Separated (F i) (G j))
    {H : Matrix Panel Panel ℂ} {ε : ℝ} (he : 0 < ε) (good : ∀ D, close D H ε → IsUnit D)
    (hit : seen p N c β mix φ ψ F G u v H (ε/2)) :
    ∃ a b, IsUnit (subtracted W ι F G u v a b) := by
  refine common_index good (covariance_close h hp hS hW sep u v (half_pos he)) ?_
  refine (frequently_curry_iff _).mpr ?_
  apply Filter.Frequently.mono hit
  intro i hi
  apply Filter.Frequently.mono hi
  rintro n ⟨a,b,e⟩
  rw [rebase] at e
  exact ⟨_,_,e⟩

end
end TargetFree

#print axioms TargetFree.seen
#print axioms TargetFree.common_index
#print axioms TargetFree.finite_comparison
