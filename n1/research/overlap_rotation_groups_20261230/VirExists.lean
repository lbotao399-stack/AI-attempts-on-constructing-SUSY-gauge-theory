import VirStrip

/-!
# Euclidean rotations produce the negative imaginary orbit of a strongly continuous unitary group
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type} {r : ℝ} {f : ι → ℝ → H} {F : ι → ℂ → H}

theorem existence [CompleteSpace H] (k : Curves r f) : ∃ V, Develops r f V := by
  obtain ⟨F,a⟩ := charts k
  obtain ⟨U,g,m⟩ := operators k a
  obtain ⟨V,e⟩ := isometry g
  refine ⟨V,fun v => ?_,fun s t v => ?_,fun v => ?_,fun i =>
    ⟨orbit U (F i),tube k a m g i,fun x hx => ?_,fun z _ t => ?_⟩⟩
  · rw [e,g.zero,ContinuousLinearMap.one_apply]
  · rw [e,e,e,g.add];rfl
  · simpa only [e] using (show Continuous (fun t => U t v) from g.strong v)
  · have p := k.pos
    rw [orbit,ofReal_re,ofReal_im,neg_zero,g.zero,ContinuousLinearMap.one_apply,
      a.axis i x (by linarith)]
  · rw [e,orbit,orbit,← ContinuousLinearMap.mul_apply,← g.add]
    simp only [sub_re,sub_im,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im]
    ring_nf

#print axioms VirtualRotation.existence
end VirtualRotation
