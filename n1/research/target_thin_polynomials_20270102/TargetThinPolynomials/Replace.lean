import TargetThinPolynomials.Consequences

/-! These are the existing boundedness and common-subsequence limit tests, with the same fitted array on each side. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
open Filter Topology
variable {z : ℕ → ℝ}
variable {β' : ℕ → ℕ → ℝ}
theorem bounded_iff (hc : IsCutoff c) (hd : ∀ m, 0 < p m)
    (hk : ∀ m, Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F)
    (hZ : ∀ m l k, slow (fun n => (K m n : ℝ)) (fun n => Z m n l k))
    (hf : ∀ m, observed (fun n => (K m n : ℝ)) m F)
    (hβ : ∀ m q, centerAt c K β' m q) :
    X.Bounded c β' ↔ ∀ m (w : Word X.R), Separate (p m) w →
      ∀ᶠ t in atTop, ∃ B : ℝ, ∀ᶠ n in atTop, ‖projected X c β' m n t w‖ ≤ B := by
  constructor
  · intro a m w hw
    filter_upwards [vanishing hc hd hk aX h hZ hf hβ m w hw] with t ht
    exact (bound_congr ht).mpr (a m w hw)
  · intro a m w hw
    obtain ⟨t,ht,ha⟩ := ((vanishing hc hd hk aX h hZ hf hβ m w hw).and (a m w hw)).exists
    exact (bound_congr ht).mp ha

theorem cutoff_iff (hc : IsCutoff c) (hd : ∀ m, 0 < p m)
    (hk : ∀ m, Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F)
    (hZ : ∀ m l k, slow (fun n => (K m n : ℝ)) (fun n => Z m n l k))
    (hf : ∀ m, observed (fun n => (K m n : ℝ)) m F)
    (hβ : ∀ m q, centerAt c K β' m q)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (S : ℕ → Word X.R → ℂ) :
    X.CutoffLimit c β' φ S ↔ ∀ m (w : Word X.R), Separate (p m) w →
      ∀ᶠ t in atTop, Tendsto (fun n => projected X c β' m (φ n) t w)
        atTop (𝓝 (S m w)) := by
  constructor
  · intro a m w hw
    filter_upwards [vanishing hc hd hk aX h hZ hf hβ m w hw] with t ht
    exact (limit_congr ht hφ _).mpr (a m w hw)
  · intro a m w hw
    obtain ⟨t,ht,ha⟩ := ((vanishing hc hd hk aX h hZ hf hβ m w hw).and (a m w hw)).exists
    exact (limit_congr ht hφ _).mp ha

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.bounded_iff
#print axioms TargetThinPolynomials.cutoff_iff
