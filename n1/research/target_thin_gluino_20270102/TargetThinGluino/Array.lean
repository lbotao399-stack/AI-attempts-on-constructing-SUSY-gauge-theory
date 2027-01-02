import TargetThinGluino.WordReach

/-! The entire infinite family of grids uses one microscopic exclusion radius per spectator word. An arbitrary link mask may select the insertion site inside the finite sum. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetBareDifferences TargetBareClover

open TargetThinRows

variable {ι : Bare →ₗ[ℂ] X.R} {F : Seeds} {J : Type} [Fintype J] {ν : ℕ}

def separation (X : RawArray p K Z) (w : Word X.R) (m n : ℕ)
    (a : Fin ν → J → Links (K m n) → ℂ) (i : Fin ν → J → Component (K m n))
    (δ : ℝ) : Prop :=
  ∀ r j U, a r j U ≠ 0 → ∀ e ∈ w, ∀ y ∈ tsupport e.2,
    gap (p m) δ (position (p m / K m n) (i r j).1) y

theorem row_zero {w : Word X.R} {r : ℕ} (hc : IsCutoff c)
    (hr : ∀ e ∈ w, reaches X r e.1)
    (a : Fin ν → J → Links (K m n) → ℂ) (i : Fin ν → J → Component (K m n))
    (v : Fin ν → J → Stencil (K m n))
    (ha : ∀ l j, Measurable (a l j)) (hb : ∀ l j, ∃ M, ∀ U, ‖a l j U‖ ≤ M)
    (hv : ∀ l j, ∀ u ∈ v l j, Tame u)
    (hd : 0 < p m) (hf : ∀ e ∈ w, ∀ y ∈ tsupport e.2, ∀ μ, |y μ| < p m / 2)
    {δ : ℝ} (hs : separation X w m n a i δ) (hδ : p m / K m n * r < δ)
    (y b d : ℝ) :
    Deleted c β (smear a i v) (insertion X m n w) y 0 b d :=
  no_debit hc w a i v ha hb hv (fun l j U h =>
    word_exclusion hr _ hd hf (hs l j U h) hδ) y b d

theorem all_cutoffs (X : RawArray p K Z) {ι : Bare →ₗ[ℂ] X.R} (aX : IsBare X (family p K F) ι)
    (h : localSpan F) (w : Word X.R) :
    ∃ r : ℕ, ∀ (m n : ℕ) (J : Type) [Fintype J] (ν : ℕ)
      (c : SU2 → ℝ) (β : ℝ) (a : Fin ν → J → Links (K m n) → ℂ)
      (i : Fin ν → J → Component (K m n)) (v : Fin ν → J → Stencil (K m n)) (δ : ℝ),
    IsCutoff c → (∀ l j, Measurable (a l j)) → (∀ l j, ∃ M, ∀ U, ‖a l j U‖ ≤ M) →
    (∀ l j, ∀ u ∈ v l j, Tame u) → 0 < p m →
    (∀ e ∈ w, ∀ y ∈ tsupport e.2, ∀ μ, |y μ| < p m / 2) →
    separation X w m n a i δ → p m / K m n * r < δ →
    ∀ y b d : ℝ, Deleted c β (smear a i v) (insertion X m n w) y 0 b d := by
  obtain ⟨r,hr⟩ := word_reach aX (family_span h p K) w
  exact ⟨r,fun _ _ _ _ _ _ _ a i v _ hc ha hb hv hd hf hs hδ =>
    row_zero hc hr a i v ha hb hv hd hf hs hδ⟩

end
end TargetThinGluino

#print axioms TargetThinGluino.separation
#print axioms TargetThinGluino.row_zero
#print axioms TargetThinGluino.all_cutoffs
