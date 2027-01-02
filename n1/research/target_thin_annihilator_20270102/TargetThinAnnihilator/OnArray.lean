import TargetThinAnnihilator.Residue
import TargetThinGluino.Reference

/-! Canonical representatives at arbitrary radius on every grid, with no choice of local primitives. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open Filter Topology
def reduceSite {N : ℕ+} (t : ℕ) (A : SiteRead N) : SiteRead N :=
  fun x U => residue t x U (A x U)

theorem representative {N : ℕ+} (t : ℕ) (hc : IsCutoff c) (A : SiteRead N) :
    sameClass β c t A (reduceSite t A) := by
  intro U hu x
  exact remainder hc hu (A x U)

theorem reduced_read {δ : ℝ} {l w : Word X.R} {v : X.R} {f : Test} {r t : ℕ}
    {β' : ℕ → ℕ → ℝ} (hc : IsCutoff c)
    (hd : 0 < p m) (hs : Apart (p m) δ (l ++ (v,f) :: w))
    (hr : ∀ e ∈ l ++ w, reaches X r e.1)
    (hk : 2 * (p m / K m n) * (t + (r:ℝ)) < δ) :
    X.value c β' m n (l ++ (v,f) :: w) =
      expectation (β' m n) c (inContext X m n l w f (reduceSite t (X.Φ m n v))) :=
  original_replace hc hd hs hr hk (representative t hc _)

theorem canonical_test {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
    {v : X.R} {β' : ℕ → ℕ → ℝ} {t : ℕ → ℕ} {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ}
    (hc : IsCutoff c) (hd : 0 < p m) (hn : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F) (ht : shrinks p K m t)
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β' φ S) :
    NullAt (p m) (S m) v ↔ ∀ (l w : Word X.R) (f : Test),
      Separate (p m) (l ++ (v,f) :: w) →
      Tendsto (fun j => expectation (β' m (φ j)) c
        (inContext X m (φ j) l w f
          (reduceSite (t (φ j)) (X.Φ m (φ j) v)))) atTop (𝓝 0) :=
  null_iff_residual (B := fun n => reduceSite (t n) (X.Φ m n v)) hc hd hn aX h ht hφ hS
    (Eventually.of_forall fun _ => representative _ hc _)

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.reduceSite
#print axioms TargetThinAnnihilator.representative
#print axioms TargetThinAnnihilator.reduced_read
#print axioms TargetThinAnnihilator.canonical_test
