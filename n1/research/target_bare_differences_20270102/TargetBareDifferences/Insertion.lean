import TargetBareDifferences.Section

/-! At one insertion the smeared derivative depends only on the image of the original label, with arbitrary other representatives. -/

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

theorem one_insertion
    (h : IsBare X mix ι) (null : NullReference X ι c β ref)
    (B : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    {k : ℕ} (i : Fin k) (μ : Fin 4) (u : Fin k → V) (g : Fin k → Test)
    (hIn : InSpace k (fun j => tsupport (g j)))
    (r : Fin k → X.R) (hr : ∀ j, π (r j) = u j)
    (a : Field → ℂ) (b : Bare) (hi : r i = X.b a + ι b) :
    W' (word (Function.update u i (π (ι (B.D μ (ref a + b))))) g) =
      -W' (word u (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) := by
  let r' := Function.update r i (ι (B.D μ (ref a + b)))
  have h' : ∀ j, π (r' j) = Function.update u i (π (ι (B.D μ (ref a + b)))) j := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [r']
    · simp [r',hj,hr]
  have fit : Bounds.Fits (fun j => tsupport (g j)) g := fun _ => Set.Subset.rfl
  have fit' := fits_update fit i (tsupport_partialDeriv_subset (EuclideanSpace.single μ 1) (g i))
  rw [take_word hl hIn fit h', take_word hl hIn fit' hr]
  have hstep := cutoff_limit_all_via_nullReference h null B hc hp hN hp' hφ hS i μ r a b hi g hIn
  exact tendsto_nhds_unique (hW _ (disjoined_word hIn r' fit))
    ((hW _ (disjoined_word hIn r fit')).neg.congr'
      ((hψ.tendsto_atTop.eventually hstep).mono (fun _ he => he.symm)))

theorem from_lift
    (h : IsBare X mix ι) (null : NullReference X ι c β ref)
    (B : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    {s : V →ₗ[ℂ] Pair} (hs : lifts X ι π s)
    (k : ℕ) (i : Fin k) (μ : Fin 4) (u : Fin k → V) (g : Fin k → Test)
    (hIn : InSpace k (fun j => tsupport (g j))) :
    W' (word (Function.update u i (action π ι ref B.D s μ (u i))) g) =
      -W' (word u (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) :=
  one_insertion h null B hc hp hN hp' hφ hψ hS hW hl i μ u g hIn
    (fun j => X.b (s (u j)).1 + ι (s (u j)).2) (fun j => hs (u j)) _ _ rfl

end
end TargetBareDifferences

#print axioms TargetBareDifferences.one_insertion
#print axioms TargetBareDifferences.from_lift
