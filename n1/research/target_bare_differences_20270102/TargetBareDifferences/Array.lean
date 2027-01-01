import TargetBareDifferences.Selection

/-! A single raw presentation can be fixed before the cutoff function, coupling, energy and analytical estimates. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology Complex
open TargetProductBridge
open scoped SchwartzMap ComplexConjugate
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
open TargetBareClover (Wave waves reference)
variable {e : ℕ → ℝ} {F : Seeds}
open TargetBareClover (calibrate_id equivariant)

def presented (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (Z : ℕ → ℕ → Wave) (F : Seeds) :
    RawArray p N (waves Z) := (family_raw p N Z F).choose

theorem is_presented (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (Z : ℕ → ℕ → Wave) (F : Seeds) :
    ∃ ι, IsBare (presented p N Z F) (family p N F) ι :=
  (family_raw p N Z F).choose_spec

theorem presentation_independent
    {Y : RawArray p N (waves Z)} {κ : Bare →ₗ[ℂ] Y.R}
    (h : IsBare Y (family p N F) κ)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (even : ∀ m, ∀ᶠ n in atTop, Even (N m n).val) :
    measured p N c β e Z F Y ↔ measured p N c β e Z F (presented p N Z F) := by
  obtain ⟨_,b⟩ := is_presented p N Z F
  exact (same_array h hc hp hN hp' cells even).symm.trans (same_array b hc hp hN hp' cells even)

def supplied (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ) : Prop :=
  ∃ (Z : ℕ → ℕ → Wave) (F : Seeds), measured p N c β e Z F (presented p N Z F)

theorem array_criterion
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (even : ∀ m, ∀ᶠ n in atTop, Even (N m n).val) :
    supplied c p N β e ↔
      ∃ (Z : ℕ → ℕ → Wave) (F : Seeds) (a : OneArray c p N β e), a.Products ∧
        a.Z = waves Z ∧ a.mix = family p N F ∧ a.ref = reference := by
  unfold supplied
  refine exists_congr fun Z => exists_congr fun F => ?_
  obtain ⟨_,h⟩ := is_presented p N Z F
  exact (same_array h hc hp hN hp' cells even).symm

theorem obtain_array
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (even : ∀ m, ∀ᶠ n in atTop, Even (N m n).val)
    (fit : supplied c p N β e) :
    ∃ a : OneArray c p N β e, a.Products := by
  obtain ⟨_,_,a,q,_⟩ := (array_criterion hc hp hN hp' cells even).mp fit
  exact ⟨a,q⟩

end
end TargetBareDifferences

#print axioms TargetBareDifferences.presented
#print axioms TargetBareDifferences.is_presented
#print axioms TargetBareDifferences.presentation_independent
#print axioms TargetBareDifferences.supplied
#print axioms TargetBareDifferences.array_criterion
#print axioms TargetBareDifferences.obtain_array
