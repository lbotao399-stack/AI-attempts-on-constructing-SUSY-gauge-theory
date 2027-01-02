import TargetThinGluino.Shrinking

/-! An exact reduction of NullAt for every placement in the actual separated limit. The residual is read against the same fields at the same cutoff and along the same selection. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open Filter Topology
variable {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {v : X.R} {β' : ℕ → ℕ → ℝ} {t : ℕ → ℕ}
variable {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {B : ∀ n, SiteRead (K m n)}
theorem residual_limit
    (hc : IsCutoff c) (hd : 0 < p m) (hn : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F) (ht : shrinks p K m t)
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β' φ S)
    (he : ∀ᶠ n in atTop, sameClass (β' m n) c (t n) (X.Φ m n v) (B n))
    {l w : Word X.R} {f : Test} (hs : Separate (p m) (l ++ (v,f) :: w)) :
    Tendsto (fun j => expectation (β' m (φ j)) c
      (inContext X m (φ j) l w f (B (φ j)))) atTop (𝓝 (S m (l ++ (v,f) :: w))) := by
  apply (hS m _ hs).congr'
  exact hφ.tendsto_atTop.eventually (replace_eventually hc hd hn aX h hs ht he)

theorem null_iff_residual
    (hc : IsCutoff c) (hd : 0 < p m) (hn : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F) (ht : shrinks p K m t)
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β' φ S)
    (he : ∀ᶠ n in atTop, sameClass (β' m n) c (t n) (X.Φ m n v) (B n)) :
    NullAt (p m) (S m) v ↔ ∀ (l w : Word X.R) (f : Test),
      Separate (p m) (l ++ (v,f) :: w) →
      Tendsto (fun j => expectation (β' m (φ j)) c
        (inContext X m (φ j) l w f (B (φ j)))) atTop (𝓝 0) := by
  constructor
  · intro hv l w f hs
    have lim := residual_limit hc hd hn aX h ht hφ hS he hs
    rwa [hv l w f hs] at lim
  · intro h0 l w f hs
    exact tendsto_nhds_unique (residual_limit hc hd hn aX h ht hφ hS he hs) (h0 l w f hs)

theorem equation_null
    (hc : IsCutoff c) (hd : 0 < p m) (hn : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F) (ht : shrinks p K m t)
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β' φ S)
    (he : ∀ᶠ n in atTop, sameClass (β' m n) c (t n) (X.Φ m n v) 0) :
    NullAt (p m) (S m) v := by
  apply (null_iff_residual (B := fun _ => 0) hc hd hn aX h ht hφ hS he).mpr
  intro l w f _
  simpa only [expectation, latticeIntegral, inContext, smear_zero, zero_mul, mul_zero, map_zero,
    integral_zero, zero_div] using (tendsto_const_nhds (f := atTop (α := ℕ)) (x := (0:ℂ)))

end
end TargetThinGluino

#print axioms TargetThinGluino.residual_limit
#print axioms TargetThinGluino.null_iff_residual
#print axioms TargetThinGluino.equation_null
