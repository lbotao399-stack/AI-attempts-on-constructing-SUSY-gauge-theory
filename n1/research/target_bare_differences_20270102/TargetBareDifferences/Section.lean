import TargetProductBridge.BareDerivative
import TargetReconstruction.Bounds.Compose

/-! Splitting the raw pair of labels over an arbitrary surjection. No invariance of its kernel under differences is needed. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetReconstruction.Bounds (word disjoined_word InSpace)
open TargetReconstruction.Bounds.Diagonal (fits_update)
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
abbrev Pair := (Field → ℂ) × Bare

def lifts (X : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R)
    (π : X.R →ₗ[ℂ] V) (s : V →ₗ[ℂ] Pair) :=
  ∀ v, π (X.b (s v).1 + ι (s v).2) = v

theorem choose_pair (h : IsBare X mix ι) (onto : Function.Surjective π) :
    ∃ s, lifts X ι π s := by
  let L := π.comp (X.b.coprod ι)
  have surj : Function.Surjective L := by
    intro v
    obtain ⟨r,rfl⟩ := onto v
    obtain ⟨u,w,b⟩ := h.labels r
    exact ⟨(u,w),congrArg π b.symm⟩
  obtain ⟨s,hs⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  exact ⟨s,fun v => DFunLike.congr_fun hs v⟩

def action (π : X.R →ₗ[ℂ] V) (ι : Bare →ₗ[ℂ] X.R) (ref : (Field → ℂ) →ₗ[ℂ] Bare)
    (B : Fin 4 → Bare →ₗ[ℂ] Bare) (s : V →ₗ[ℂ] Pair) (i : Fin 4) : V →ₗ[ℂ] V :=
  π.comp (ι.comp ((B i).comp ((ref.coprod LinearMap.id).comp s)))

theorem action_apply (B : Fin 4 → Bare →ₗ[ℂ] Bare) (s : V →ₗ[ℂ] Pair) (i : Fin 4) (v : V) :
    action (X := X) π ι ref B s i v = π (ι (B i (ref (s v).1 + (s v).2))) := rfl

theorem take_word {k : ℕ} {K : Fin k → Set Space} {g : Fin k → Test}
    {W : Word X.R → ℂ} {W' : Word V → ℂ}
    (hlim : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    (hIn : InSpace k K) (hg : Bounds.Fits K g)
    {r : Fin k → X.R} {u : Fin k → V} (hu : ∀ j, π (r j) = u j) :
    W' (word u g) = W (word r g) := by
  rw [← hlim _ (disjoined_word hIn r hg)]
  simp only [Bounds.word, List.map_ofFn, Function.comp_def, hu]

end
end TargetBareDifferences

#print axioms TargetBareDifferences.Pair
#print axioms TargetBareDifferences.lifts
#print axioms TargetBareDifferences.choose_pair
#print axioms TargetBareDifferences.action
#print axioms TargetBareDifferences.action_apply
#print axioms TargetBareDifferences.take_word
