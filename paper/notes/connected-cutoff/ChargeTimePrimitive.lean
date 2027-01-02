import ChargeProfileDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Compact temporal primitives for normalized charge tests -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paper
open Filter LineDeriv MeasureTheory Set
open scoped Topology SchwartzMap ContDiff
noncomputable section
variable {h : ℕ → 𝓢(Space,ℂ)}

theorem chargeTimeTest_smooth (h : ℕ → 𝓢(Space,ℂ)) :
    ContDiff ℝ ∞ (chargeTimeTest h) := by
  have hs : ContDiff ℝ ∞ (fun τ : ℝ => EuclideanSpace.single (3:Fin 4) τ) := by
    have he : (fun τ : ℝ => EuclideanSpace.single (3:Fin 4) τ) =
        fun τ : ℝ => τ • EuclideanSpace.single (3:Fin 4) (1:ℝ) := by
      ext τ i
      by_cases hi : i = 3 <;> simp [hi]
    rw [he]
    exact contDiff_id.smul contDiff_const
  exact Complex.reCLM.contDiff.comp ((h 0).smooth'.comp hs)

theorem charge_time_primitive {t u : ℝ → ℝ}
    (ht : HasCompactSupport t) (hu : HasCompactSupport u)
    (hdt : ContDiff ℝ ∞ t) (hdu : ContDiff ℝ ∞ u)
    (hi : ∫ x, t x = ∫ x, u x) :
    ∃ p : ℝ → ℝ, HasCompactSupport p ∧ ContDiff ℝ ∞ p ∧
      ∀ x, HasDerivAt p (t x - u x) x := by
  let d := t - u
  have hd : HasCompactSupport d := ht.sub hu
  have hs : ContDiff ℝ ∞ d := hdt.sub hdu
  have h0 : ∫ x, d x = 0 := by
    rw [show d = (fun x => t x - u x) from rfl,
      integral_sub (hdt.continuous.integrable_of_hasCompactSupport ht)
        (hdu.continuous.integrable_of_hasCompactSupport hu),hi,sub_self]
  obtain ⟨A,hA⟩ := hd.exists_bound_of_continuousOn (f:=id) continuousOn_id
  let a := -A-1
  let p (x : ℝ) := ∫ s in a..x, d s
  have hp (x : ℝ) : HasDerivAt p (d x) x :=
    intervalIntegral.integral_hasDerivAt_right (hs.continuous.intervalIntegrable _ _)
      hs.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hs.continuous.continuousAt
  refine ⟨p,?_,?_,hp⟩
  · refine (isCompact_Icc (a:=a) (b:=A)).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => ?_) isClosed_Icc)
    have hB (s : ℝ) (hs' : s ∈ Function.support d) : a < s ∧ s ≤ A := by
      have h := abs_le.mp (show |s| ≤ A from hA s (subset_tsupport d hs'))
      exact ⟨(sub_one_lt _).trans_le h.1,h.2⟩
    constructor
    · by_contra! hlt
      apply hx
      unfold p
      rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hlt.le]
      apply neg_eq_zero.mpr
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro s hs'
      by_contra hn
      exact (hB s hn).1.not_ge hs'.2
    · by_contra! hlt
      apply hx
      exact (intervalIntegral.integral_eq_integral_of_support_subset
        (fun s hs' => ⟨(hB s hs').1,(hB s hs').2.trans hlt.le⟩)).trans h0
  · rw [contDiff_infty_iff_deriv]
    exact ⟨fun x => (hp x).differentiableAt,(funext fun x => (hp x).deriv).symm ▸ hs⟩

end
end Paper
