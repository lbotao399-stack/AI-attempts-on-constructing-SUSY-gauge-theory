import XuGap.CircleMotion

/-! A direct port of the original radial displacement identity.
Pinned Lean4.19 trust-zero replay EXIT0, no warnings, both printed declarations only allowed logic axioms Dec28.  It does not realize the physical
hypotheses; the actual-sector supplier is the separate mathematical note. -/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} {S : ℝ}

/-- Direct algebraic bound for the exact original Descent (9). -/
theorem actual_displacement_estimate
    {Q : ℝ → H →L[ℂ] H}
    {Z Y W : ℝ → ℝ → H →L[ℂ] H}
    {M : ℝ → ℝ → ℝ → H →L[ℂ] H}
    (hp : ∀ E, 0 < E → ‖P E‖ ≤ 1)
    (hq : ∀ E : ℝ, 0 < E → E ≤ 1 →
      ‖Q E‖ ≤ 2*√E ∧ Q E Ω = 0 ∧ Commute (P E) (Q E))
    (hZ : ShellEstimate P Ω S 3 (1/2) Z)
    (hM : RadialShell P Ω S M)
    (hY : ShellEstimate P Ω S (7/2) (5/2) Y)
    (hW : ShellEstimate P Ω S (7/2) (3/2) W) :
    ShellEstimate P Ω S (7/2) (1/2) (displacementError (H := H) Q Z M Y W) := by
  have h := (hZ.add (hM.integrate hp)).variation Q false hq
  rw [show (3:ℝ)+1/2 = 7/2 by norm_num] at h
  have hy := hY.weaken (c := 7/2) (d := 1/2) le_rfl (by norm_num)
  have hw := hW.weaken (c := 7/2) (d := 1/2) le_rfl (by norm_num)
  exact (h.add hy).sub hw

variable (T : ShellTranslations P Ω)
    {A : CompressedSpinor H} {v : ℂ} {w : Momentum}

/-- Use the actual compressed primitive, rather than introducing an
arbitrary second motion record. The physical fields must come from the
same source identity, separately established. -/
theorem ShellTranslations.rooted_of_actual_identity
    (hp : ∀ E, 0 < E → ‖P E‖ ≤ 1)
    (K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H)
    (h : ∀ u : WeylPair, spinRay u 0 = 1 →
      ⟪w,spinRay u⟫_ℝ = 0 → ∀ χ : CompactTransfer,
      (∀ k ∈ tsupport χ.f, ⟪k,spinRay u⟫_ℝ ≠ 0) →
      ∃ (Q : ℝ → H →L[ℂ] H)
        (Z Y W : ℝ → ℝ → H →L[ℂ] H)
        (M : ℝ → ℝ → ℝ → H →L[ℂ] H),
        (∀ E : ℝ, 0 < E → E ≤ 1 →
          ‖Q E‖ ≤ 2*√E ∧ Q E Ω = 0 ∧ Commute (P E) (Q E)) ∧
        ShellEstimate P Ω S 3 (1/2) Z ∧ RadialShell P Ω S M ∧
        ShellEstimate P Ω S (7/2) (5/2) Y ∧
        ShellEstimate P Ω S (7/2) (3/2) W ∧
        (∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S →
          displacementError (H := H) Q Z M Y W E s =
          shellRead (χ.root v ((s*E) • w)).test (s*E) (T.orbit A u E) -
            T.gradient K (conj u) (χ.directional (spinRay u)).test E s)) :
    T.RootedGradient S A v w := by
  refine ⟨K, fun u hu hw χ hχ => ?_⟩
  obtain ⟨Q,Z,Y,W,M,hq,hZ,hM,hY,hW,hid⟩ := h u hu hw χ hχ
  exact (actual_displacement_estimate hp hq hZ hM hY hW).congr hid

#print axioms XuGap.actual_displacement_estimate
#print axioms XuGap.ShellTranslations.rooted_of_actual_identity
end XuGap
