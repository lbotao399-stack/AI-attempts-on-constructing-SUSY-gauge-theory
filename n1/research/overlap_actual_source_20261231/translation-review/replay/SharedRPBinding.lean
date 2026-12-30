import CanonicalTranslationLimit

/-! A small dependent binding adapter, independently authored during review.
Construct the reflection receiver directly from the SAME corrected compact
source and period limits used by TranslationData. This avoids a separately
chosen Q/T pair. The original Step16 comparison hypothesis is unchanged.
It does not establish the physical microscopic corrected source or identify
it with the literal finite target; those are still supplier obligations. -/
noncomputable section
open Filter Step16Joint Step18Prep Step18.Canonical Step17Prep
open scoped Topology Matrix ComplexOrder SchwartzMap
namespace Step17IndependentReview

/-- Exact same Q/T at every label, joint test, depth and period, not only same
limit. We ask for the existing Step16/18 comparison bound on D.cutoff itself.
No new error rate or uniformity assumption is introduced. -/
def sharedCompactRP {d16 : Step18Prep.Step16CompactData} (D : Step17Prep.TranslationData d16)
    (R : LabelReflection) (axis : Fin 4) (u : ℝ)
    (hcompare : ∀ m (w : Fin m → CompactHalfWord axis u), ∀ᶠ p in atTop,
      ∃ (A M : ℕ → ℝ) (C : ℝ) (E : ℕ → ℕ → ℝ), 1 ≤ M 0 ∧
       (∀ j, 3 * M j ≤ M (j+1)) ∧
       (∀ᶠ t in atTop, Tendsto (E t) atTop (𝓝 0)) ∧
       ∀ᶠ t in atTop, ∀ᶠ j in atTop, ∃ B : Matrix (Fin m) (Fin m) ℂ,
         B.PosSemidef ∧ ∀ i l, ‖B i l - compactRawGram
           (fun k ll f => D.cutoff p j k ll f) R axis u (w i) (w l)‖ ≤
           A t * (1/2:ℝ)^(j-t) + C * (M (t-1))^(-(1/20:ℝ)) + E t j) :
    {rp : CompactRPSourceData d16.hierarchy R axis u //
      (∀ p j k l f, rp.cutoff p j k l f = D.cutoff p j k l f) ∧
      (∀ p k l f, rp.period p k l f = D.period p k l f)} :=
  ⟨d16.rpData R axis u (fun p j k l f => D.cutoff p j k l f)
      (fun p k l f => D.period p k l f) D.cutoff_limit D.volume_limit hcompare,
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩

#print axioms sharedCompactRP
end Step17IndependentReview
