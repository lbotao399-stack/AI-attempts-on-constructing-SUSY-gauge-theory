import ChargeLimit.MeanSpectrum

/-! Energy on an unseparated table. No ergodicity hypothesis enters
the proof of spectral support for the aggregate. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.GNS
open Physical Ordered

theorem energy_iff_table {m : Word → ℂ} (p : FieldNumbers m) (h : Invariant (entry m)) :
    EnergyNumbers (entry m) ↔ spectralTable m := by
  let D : Data := ⟨fun _ _ => 0⟩
  let R := hilbert p.positive
  let W := R.prior h D p
  have he : vacuumNumber (kinBase W) = m := funext fun w => R.moment h D _ w
  rw [← he]
  constructor
  · exact fun ht => spectrum_table W (Realization.spectrum W (R.canonical h D p) ht)
  · intro ht
    obtain ⟨B⟩ := test_family_exists
    exact Realization.energy W (spectrum_codes W B (F:=outside) subset_closure
      (fun f hf w => ht f hf _ (B.compact w)))

variable {S : Type*} [MeasurableSpace S] {P : Measure S}
  {M : S → Word → ℂ} {m : Word → ℂ}

def WordMean (P : Measure S) (M : S → Word → ℂ) (m : Word → ℂ) : Prop :=
  ∀ w, MeanValue P (fun s => M s w) (m w)

namespace WordMean
variable (h : WordMean P M m)
include h

lemma compact : CompactMean P M m := fun w _ => h w

lemma pair (x y : Word) :
    MeanValue P (fun s => entry (M s) x y) (entry m x y) := by
  induction x generalizing y with
  | nil => exact h _
  | cons e x ih =>
    rcases e with ⟨r,f⟩
    simp only [entry]
    exact MeanValue.sum _ fun _ _ => MeanValue.scale _ (ih _)

lemma form (u v : Formal) :
    MeanValue P (fun s => gram (entry (M s)) u v) (gram (entry m) u v) := by
  unfold gram Finsupp.sum
  exact MeanValue.sum _ fun _ _ => MeanValue.sum _ fun _ _ => MeanValue.scale _ (h.pair _ _)

lemma invariant (hs : ∀ᵐ s ∂P, Invariant (entry (M s))) : Invariant (entry m) := by
  intro a A u v
  rw [← (h.form _ _).mean,← (h.pair _ _).mean]
  exact integral_congr_ae (hs.mono fun _ g => g a A u v)

lemma positive (hs : ∀ᵐ s ∂P, Positive (entry (M s))) : Positive (entry m) where
  hermitian u v := by
    rw [← (h.pair u v).mean,← (h.pair v u).mean,Complex.star_def,← integral_conj]
    exact integral_congr_ae (hs.mono fun _ g => g.hermitian u v)
  nonnegative u := by
    have he : (∫ s, (gram (entry (M s)) u u).re ∂P) = (gram (entry m) u u).re :=
      (integral_re (h.form u u).integrable).trans (congrArg Complex.re (h.form u u).mean)
    rw [← he]
    exact integral_nonneg_of_ae (hs.mono fun _ g => g.nonnegative u)

end WordMean
end ChargeLimit.GNS
