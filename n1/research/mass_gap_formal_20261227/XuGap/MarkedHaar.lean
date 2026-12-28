import XuGap.PairBoundary

/-!
# Pointwise and integrated criteria with the true denominator

For both boundary conditions, existence of a single admitted field
with the four-mode coordinate property is necessary and sufficient.
The marked and vacuum densities have disjoint nonzero sets.
-/

noncomputable section
open Matrix MeasureTheory Set
namespace XuGap

variable {n : ℕ} [NeZero n] (b : PairBoundary) {β : ℝ} {f g : BoxSite n → ℝ}

theorem PairBoundary.mark_pos_iff (hn : Even n)
    (hf : plusTests f g) (U : BoxGauge n) :
    0 < b.mark β f g U ↔ 0 < b.faceProduct β U ∧ markedKernel (b.dirac U) f g := by
  constructor
  · intro h
    have hs := pos_of_mul_pos_right h (b.gauge_nonneg β U)
    have ha := pos_of_mul_pos_left h hs.le
    exact ⟨ha, ((b.charged ha.ne').plusPair_iff hn hf).mp hs⟩
  · rintro ⟨ha,hk⟩
    exact mul_pos ha (((b.charged ha.ne').plusPair_iff hn hf).mpr hk)

theorem PairBoundary.vac_mark_zero (hn : Even n)
    (hf : plusTests f g) (U : BoxGauge n) :
    b.vac β U * b.mark β f g U = 0 := by
  by_cases hu : b.mark β f g U = 0
  · rw [hu,mul_zero]
  have hp := lt_of_le_of_ne (b.mark_nonneg hn β hf U) (Ne.symm hu)
  obtain ⟨ha,hk⟩ := (b.mark_pos_iff hn hf U).mp hp
  rw [b.vac_formula, (b.charged ha.ne').no_vacuum hn (by rw [hk.1]; norm_num),
    Complex.zero_re, mul_zero, zero_mul]

theorem PairBoundary.mark_ae_zero (hn : Even n) (β : ℝ)
    (hf : plusTests f g) :
    ∀ᵐ U ∂b.law n β, plusPairValue (b.dirac U) f g = 0 := by
  cases b
  · filter_upwards [vacuumLaw_regular hn β] with U hu
    exact (physical_charged hu.1).plusPair_regular hn hf hu.2
  · filter_upwards [magneticLaw_regular hn β] with U hu
    exact (magnetic_charged hu.1).plusPair_regular hn hf hu.2

theorem PairBoundary.numerator_nonneg (hn : Even n) (β : ℝ) (hf : plusTests f g) :
    0 ≤ b.numerator β f g := integral_nonneg (b.mark_nonneg hn β hf)

theorem PairBoundary.numerator_pos_iff (hn : Even n) (β : ℝ) (hf : plusTests f g) :
    0 < b.numerator β f g ↔
      ∃ U : BoxGauge n, 0 < b.faceProduct β U ∧ markedKernel (b.dirac U) f g := by
  constructor
  · intro h
    by_contra! hc
    have hz : b.mark β f g = 0 := by
      funext U
      apply le_antisymm _ (b.mark_nonneg hn β hf U)
      by_contra! he
      have hs := (b.mark_pos_iff hn hf U).mp he
      exact hc U hs.1 hs.2
    simp [numerator, hz] at h
  · rintro ⟨U,hu,hk⟩
    have hp := (b.mark_pos_iff hn hf U).mpr ⟨hu,hk⟩
    exact integral_pos_of_integrable_nonneg_nonzero (x := U) (b.mark_continuous β f g)
      (b.mark_integrable β f g) (b.mark_nonneg hn β hf) hp.ne'

theorem PairBoundary.mean_nonneg (hn : Even n) (β : ℝ) (hf : plusTests f g) :
    0 ≤ b.pairMean β f g :=
  div_nonneg (b.numerator_nonneg hn β hf) (b.partition_pos hn β).le

theorem PairBoundary.mean_pos_iff (hn : Even n) (β : ℝ) (hf : plusTests f g) :
    0 < b.pairMean β f g ↔
      ∃ U : BoxGauge n, 0 < b.faceProduct β U ∧ markedKernel (b.dirac U) f g := by
  rw [pairMean, ← b.numerator_pos_iff hn β hf, lt_div_iff₀ (b.partition_pos hn β), zero_mul]

theorem magneticFlat_mark_zero (hn : Even n) (β : ℝ) (hf : plusTests f g) :
    PairBoundary.magnetic.mark β f g (magneticBox n) = 0 := by
  have hh := magnetic_charged (magneticRegion_flat (n := n) (β := β))
  change magneticDensity β (magneticBox n) * plusPairValue (magneticOverlap (magneticBox n)) f g = 0
  rw [hh.plusPair_regular hn hf (magneticFlat_det n), mul_zero]

end XuGap

#print axioms XuGap.PairBoundary.mark_pos_iff
#print axioms XuGap.PairBoundary.vac_mark_zero
#print axioms XuGap.PairBoundary.mark_ae_zero
#print axioms XuGap.PairBoundary.numerator_nonneg
#print axioms XuGap.PairBoundary.numerator_pos_iff
#print axioms XuGap.PairBoundary.mean_nonneg
#print axioms XuGap.PairBoundary.mean_pos_iff
#print axioms XuGap.magneticFlat_mark_zero
