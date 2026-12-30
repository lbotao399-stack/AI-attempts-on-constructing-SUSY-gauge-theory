import VacuumTests.OpenSet
import XuGap.LiftEdge
import XuGap.BufferedState
import XuGap.LorentzDomain

/-! Vanishing on a real interval also gives vanishing after a positive imaginary time. At time one this is the original smoothing operator. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}

theorem imaginary_zero {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ z ∈ upperEdge, HasDerivWithinAt f (g z) upperEdge z)
    (hz : ∀ t : ℝ, |t| < r → g t = 0) : g Complex.I = 0 := by
  have he (t : ℝ) : f t - f 0 = 0 := by
    have h (x : ℝ) : HasDerivAt (fun y : ℝ => f y) (0:ℂ) x :=
      edge_recovery hr hd hz x ▸ real_deriv (hd (x:ℂ) (by simp [upperEdge]))
    exact sub_eq_zero.mpr ((is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
      (fun x => (h x).deriv) t 0).trans (by simp))
  have hc : ∀ᶠ z : ℂ in 𝓝 Complex.I, f z = f 0 := by
    filter_upwards [((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show (0:ℝ) < Complex.I.im by simp))] with z hz'
    exact sub_eq_zero.mp (upper_unique (f := fun w => f w - f 0) hr
      (fun w hw => ⟨_,(hd w hw).sub_const _⟩) (fun t _ => he t) z hz')
  have hm : upperEdge ∈ 𝓝 Complex.I :=
    Complex.continuous_im.continuousAt.preimage_mem_nhds (Ici_mem_nhds (by simp))
  exact ((hd _ (mem_of_mem_nhds hm)).hasDerivAt hm).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hc)

theorem wave_at_I (p : FourMomentum) : wave (frequency (axis 0) p) Complex.I = bufferSymbol p := by
  have e : frequency (axis 0) p = max p.1 0 := by
    change max 0 ((coordinateAxis 0).1 * p.1 + ⟪(coordinateAxis 0).2,p.2⟫_ℝ) = _
    simp [coordinateAxis,max_comm]
  rw [wave,e,bufferSymbol,Complex.ofReal_exp,Complex.ofReal_neg,mul_left_comm,
    Complex.I_mul_I,mul_neg_one]

omit [CompleteSpace H] in
theorem buffer_test (S : JointSpectrum H) (u v : H)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ⟪u,S.move (t • axis 0) v⟫_ℂ = 0) :
    ⟪S.buffer u,v⟫_ℂ = 0 := by
  let d := axis 0
  have hd : forward d := by
    change ‖(coordinateAxis 0).2‖ ≤ (coordinateAxis 0).1
    simp [coordinateAxis]
  have hn (p) : 0 ≤ frequency d p := le_max_left _ _
  have law (s : ℝ) : S.read (fun p => wave (frequency d p) s) = S.move (s • d) :=
    S.congr (wave_symbol (frequency_measurable d) hn (by simp [upperEdge]))
      (translationWave_bounded _) (wave_agrees hd s)
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h
  let f := fun w : ℂ => S.read (fun p => primitive (frequency d p) w) v
  let g := fun w : ℂ => S.read (fun p => wave (frequency d p) w) v
  have hi : ⟪u,g Complex.I⟫_ℂ = 0 := by
    apply imaginary_zero (f := (innerSL ℂ u) ∘ f) (g := (innerSL ℂ u) ∘ g) hδ
      (fun z hz => (innerSL ℂ u).hasFDerivAt.comp_hasDerivWithinAt _
        (spectral_deriv (frequency_measurable d) hn S v hz))
    intro y hy
    change ⟪u,S.read (fun p => wave (frequency d p) y) v⟫_ℂ = 0
    rw [law]
    exact hb (by simpa using hy)
  have e := S.starLaw bufferSymbol_bounded u v
  simp only [bufferSymbol,Complex.star_def,Complex.conj_ofReal] at e
  refine e.trans ?_
  simpa only [g,d,wave_at_I,bufferSymbol] using hi

#print axioms XuGap.VacuumTests.imaginary_zero
#print axioms XuGap.VacuumTests.wave_at_I
#print axioms XuGap.VacuumTests.buffer_test

end XuGap.VacuumTests
