import XuGap.ActualBoundaryRectangle
noncomputable section
open MeasureTheory Set Filter Topology Complex intervalIntegral Metric
open scoped Interval Real
namespace XuGap
def actualZeroExtension (f : ℂ → ℂ) (z : ℂ) := if 0 ≤ z.im then f z else 0
def actualOpenStrip (a b : ℝ) : Set ℂ := {z | a<z.re ∧ z.re<b}
theorem actualOpenStrip_open (a b : ℝ) : IsOpen (actualOpenStrip a b) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

theorem actualZeroExtension_cont (f : ℂ → ℂ) (a b : ℝ)
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hzero : ∀ x : ℝ, a<x → x<b → f (x:ℂ)=0) :
    ContinuousOn (actualZeroExtension f) (actualOpenStrip a b) := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  change a<z.re ∧ z.re<b at hz
  by_cases him : 0 ≤ z.im
  · obtain ⟨δ,hδ,hh⟩ := (Metric.continuousOn_iff.1 hc z him) ε hε
    by_cases hp : 0 < z.im
    · refine ⟨min δ z.im,lt_min hδ hp,?_⟩
      intro w hw hdist
      have hwIm : 0 ≤ w.im := by
        have h := Complex.abs_im_le_norm (w-z)
        rw [Complex.sub_im] at h
        have h' := (lt_min_iff.mp hdist).2
        rw [dist_eq_norm] at h'
        have := (abs_lt.mp (h.trans_lt h')).1
        linarith
      simp only [actualZeroExtension,if_pos him,if_pos hwIm]
      exact hh w hwIm (lt_min_iff.mp hdist).1
    · have hz0 : z.im=0 := le_antisymm (le_of_not_gt hp) him
      have hz' : (z.re:ℂ)=z := by apply Complex.ext <;> simp [hz0]
      have hFz := hzero z.re hz.1 hz.2
      rw [hz'] at hFz
      refine ⟨δ,hδ,?_⟩
      intro w hw hdist
      by_cases hw' : 0 ≤ w.im
      · simpa [actualZeroExtension,him,hw'] using hh w hw' hdist
      · simp [actualZeroExtension,him,hw',hFz,hε]
  · refine ⟨-z.im,by linarith [lt_of_not_ge him],?_⟩
    intro w hw hdist
    have hw' : ¬ 0 ≤ w.im := by
      intro hpos
      have h := Complex.abs_im_le_norm (w-z)
      rw [Complex.sub_im] at h
      rw [dist_eq_norm] at hdist
      have := (abs_lt.mp (h.trans_lt hdist)).2
      linarith
    simp [actualZeroExtension,him,hw',hε]

#print axioms XuGap.actualOpenStrip_open
#print axioms XuGap.actualZeroExtension_cont
end XuGap
