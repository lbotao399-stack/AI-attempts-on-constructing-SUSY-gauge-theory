import D4Bridge.PhaseGain

/-! One fixed compact multiplier suffices at large transfer. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ContDiff ENat

def sixSymbol (k : Momentum) : ℝ := ∑ j, (k j)^6

theorem six_pos {k : Momentum} (h : k ≠ 0) : 0 < sixSymbol k := by
  obtain ⟨j,hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra! h'
    exact h (by ext j; exact h' j)
  unfold sixSymbol
  apply Finset.sum_pos' (fun i _ => by positivity)
  exact ⟨j,Finset.mem_univ _,by positivity⟩

theorem six_smooth : ContDiff ℝ ∞ sixSymbol := by
  unfold sixSymbol
  exact ContDiff.sum (fun j _ => (EuclideanSpace.proj j : Momentum →L[ℝ] ℝ).contDiff.pow 6)

def dividedRing : CompactTransfer where
  f k := centerRing.f k * (sixSymbol k:ℂ)⁻¹
  compact := centerRing.compact.mul_right
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases h : k = 0
    · subst k
      have ht := (isClosed_tsupport centerRing.f).isOpen_compl.mem_nhds centerRing_zero
      refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [ht] with y hy
      rw [image_eq_zero_of_nmem_tsupport hy,zero_mul]
    · have hn : (sixSymbol k:ℂ) ≠ 0 := by exact_mod_cast (six_pos h).ne'
      exact centerRing.smooth.contDiffAt.mul
        ((Complex.ofRealCLM.contDiff.comp six_smooth).contDiffAt.inv hn)

theorem divided_support : tsupport dividedRing.f ⊆ tsupport centerRing.f := by
  apply closure_mono
  intro k h
  exact left_ne_zero_of_mul h

theorem divided_value (k : Momentum) :
    (∑ j, (k j:ℂ)^6) * dividedRing.test k = centerRing.test k := by
  have hc : (sixSymbol k:ℂ) = ∑ j, (k j:ℂ)^6 := by simp [sixSymbol]
  rw [← hc]
  change (sixSymbol k:ℂ) * (centerRing.f k * (sixSymbol k:ℂ)⁻¹) = centerRing.f k
  by_cases h : k = 0
  · subst k
    rw [image_eq_zero_of_nmem_tsupport centerRing_zero,zero_mul,mul_zero]
  · have hn : (sixSymbol k:ℂ) ≠ 0 := by exact_mod_cast (six_pos h).ne'
    field_simp

theorem divided_rescale (f : SpaceTest) (k : Momentum) {s : ℝ} (hs : 0 < s) :
    ∑ j, testPhase (sixTest j f) k * dividedRing.test (s⁻¹ • k) =
      (s:ℂ)^6 * (testPhase f k * centerRing.test (s⁻¹ • k)) := by
  rw [← divided_value (s⁻¹ • k)]
  simp only [gain_six,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv,
    mul_pow,inv_pow,← Finset.mul_sum,← Finset.sum_mul]
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp
  ring

#print axioms XuGap.NativeSchwartz.sixSymbol
#print axioms XuGap.NativeSchwartz.six_pos
#print axioms XuGap.NativeSchwartz.six_smooth
#print axioms XuGap.NativeSchwartz.dividedRing
#print axioms XuGap.NativeSchwartz.divided_support
#print axioms XuGap.NativeSchwartz.divided_value
#print axioms XuGap.NativeSchwartz.divided_rescale
end XuGap.NativeSchwartz
