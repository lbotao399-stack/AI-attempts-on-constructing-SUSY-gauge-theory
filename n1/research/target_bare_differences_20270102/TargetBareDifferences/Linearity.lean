import TargetBareDifferences.Section
import TargetBareDifferences.Order

/-! Ordered linearity by the two actual limits. No point values or regularity of the limit theory enter. -/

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
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}

open TargetReconstruction.Bounds (supportNode arrayNode separate_word)

theorem pass_identity {a b c : ℕ → ℂ} {x y w z : ℂ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 w)) (he : ∀ᶠ n in atTop, a n = z * b n + c n) :
    x = z * y + w :=
  tendsto_nhds_unique (ha.congr' he) ((tendsto_const_nhds.mul hb).add hc)

theorem raw_slot
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hp' : Tendsto p atTop atTop)
    (hψ : StrictMono ψ) (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    {k : ℕ} (r : Fin k → X.R) (g : Fin k → Test)
    (hIn : InSpace k (fun j => tsupport (g j))) (i : Fin k) (z : ℂ) (x y : X.R) :
    W (word (Function.update r i (z • x + y)) g) =
      z * W (word (Function.update r i x) g) + W (word (Function.update r i y) g) := by
  have fit : Bounds.Fits (fun j => tsupport (g j)) g := fun _ => Set.Subset.rfl
  have seq (a : X.R) := hW _ (disjoined_word hIn (Function.update r i a) fit)
  apply pass_identity (seq _) (seq _) (seq _)
  filter_upwards [hψ.tendsto_atTop.eventually (hp'.eventually (supportNode.2.2 _ _ hIn))]
    with m hm
  have cut (a : X.R) := hS (ψ m) _ (separate_word hm (Function.update r i a) fit)
  exact pass_identity (cut _) (cut _) (cut _) (Eventually.of_forall fun n =>
    (arrayNode c p N β Z X hc hp (ψ m) (φ n) k _).label r g fit i z x y)

theorem projected_slot
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hp' : Tendsto p atTop atTop)
    (hψ : StrictMono ψ) (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w) (onto : Function.Surjective π)
    {k : ℕ} (v : Fin k → V) (g : Fin k → Test)
    (hIn : InSpace k (fun j => tsupport (g j))) (i : Fin k) (z : ℂ) (x y : V) :
    W' (word (Function.update v i (z • x + y)) g) =
      z * W' (word (Function.update v i x) g) + W' (word (Function.update v i y) g) := by
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (v : V) : π (s v) = v := DFunLike.congr_fun hs v
  have eq (a : V) :
      W' (word (Function.update v i a) g) = W (word (Function.update (s ∘ v) i (s a)) g) := by
    apply take_word hl hIn (fun _ => Set.Subset.rfl)
    intro j
    by_cases h : j = i
    · subst j
      simp [right]
    · simp [Function.comp_def,h,right]
  rw [eq,eq,eq,map_add,map_smul,raw_slot hc hp hp' hψ hS hW _ _ hIn]

end
end TargetBareDifferences

#print axioms TargetBareDifferences.pass_identity
#print axioms TargetBareDifferences.raw_slot
#print axioms TargetBareDifferences.projected_slot
