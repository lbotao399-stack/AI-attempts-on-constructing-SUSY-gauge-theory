import ChargeLimit.WardCounted
import ChargeLimit.PartBound

/-! Ward identities commute with a probability mean of arbitrary
local moment lists. There is no spectral or ergodic assumption and
no analytic continuation in this result. Positivity of the clock
reading takes care of its off-diagonal form. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.GNS
open Physical Ordered
variable {S : Type} [MeasurableSpace S] {P : Measure S}
  {M : S → Word → ℂ} {m : Word → ℂ}

lemma MeanValue.re_zero {x : S → ℂ} {y : ℂ} (h : MeanValue P x y)
    (hx : ∀ᵐ s ∂P, 0 ≤ (x s).re) :
    y.re = 0 ↔ ∀ᵐ s ∂P, (x s).re = 0 := by
  have he : (∫ s, (x s).re ∂P) = y.re :=
    (integral_re h.integrable).trans (congrArg Complex.re h.mean)
  rw [← he]
  exact integral_eq_zero_iff_of_nonneg_ae hx h.integrable.re

lemma LocalMoments.clock_nonneg (h : LocalMoments m) (z y : ℂ) :
    0 ≤ Ward.vacuumTest m z y := by
  obtain ⟨T,W,_,he⟩ := h.cyclic
  rw [← he,Ward.vacuum_eval]
  exact Cells.trace_nonneg ..

namespace WordMean
variable (h : WordMean P M m) (hs : ∀ᵐ s ∂P, LocalMoments (M s))
include h hs

theorem square_zero (v : Formal) :
    square m v = 0 ↔ ∀ᵐ s ∂P, square (M s) v = 0 :=
  (h.form v v).re_zero (hs.mono fun _ g => g.fields.positive.nonnegative v)

theorem clock_zero (z y : ℂ) :
    Ward.vacuumTest m z y = 0 ↔ ∀ᵐ s ∂P, Ward.vacuumTest (M s) z y = 0 :=
  (h.read (Ward.clock z y (ket []))).re_zero (hs.mono fun _ g => g.clock_nonneg z y)

theorem counted_ward [IsProbabilityMeasure P] (B : TestFamily) (z y w : ℂ) :
    Ward.Counted B m z y w ↔ ∀ᵐ s ∂P, Ward.Counted B (M s) z y w := by
  constructor
  · intro hw
    have he : ∀ᵐ s ∂P, ∀ i b, Ward.error B (M s) z y w i b = 0 :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun b =>
        (h.square_zero hs _).mp (hw.equations i b)
    filter_upwards [(h.clock_zero hs z y).mp hw.vacuum,he] with s ht hh
    exact ⟨hw.nonzero,ht,hh⟩
  intro hw
  obtain ⟨_,ha⟩ := hw.exists
  exact ⟨ha.nonzero,(h.clock_zero hs z y).mpr (hw.mono fun _ g => g.vacuum),
    fun i b => (h.square_zero hs _).mpr (hw.mono fun _ g => g.equations i b)⟩

theorem ward_iff [IsProbabilityMeasure P] (z y w : ℂ) :
    Ward.Tests m z y w ↔ ∀ᵐ s ∂P, Ward.Tests (M s) z y w := by
  obtain ⟨B⟩ := test_family_exists
  rw [← Ward.counted_iff B (h.local_mean hs),h.counted_ward hs]
  exact eventually_congr (hs.mono fun _ g => Ward.counted_iff B g)

end WordMean
end ChargeLimit.GNS
