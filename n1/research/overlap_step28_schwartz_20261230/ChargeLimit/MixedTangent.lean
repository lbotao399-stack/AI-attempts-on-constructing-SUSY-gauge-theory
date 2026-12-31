import ChargeLimit.WordTangent

/-! A sharp off-diagonal estimate by differentiation of the
polarization formula for reflected translates. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex

namespace Polar

lemma reverse_derivative {f : ℝ → ℂ} {d : ℂ} (hf : HasDerivAt f d 0) :
    HasDerivAt (fun r : ℝ => star (f (-r))) (-star d) 0 := by
  have hn : HasDerivAt f d (-(0 : ℝ)) := by simpa
  simpa [Function.comp_def] using (hn.scomp 0 (hasDerivAt_neg' (0 : ℝ))).star

lemma real_part {d c : ℂ} {p q : ℝ}
    (he : I * p - I * q =
      2 * (I * c * d + star (I * c) * -star d)) :
    p - q = 4 * (c*d).re := by
  have hm := congrArg Complex.im he
  simp [mul_im,mul_re] at hm
  rw [mul_re]
  linarith

end Polar

namespace Tangent
variable (h : Tangent G S) (w : ShiftLaw G S)
include w in
lemma polar (hg : Gram G) (ht : 0 < t) (a : Three) (x y : D) (c : ℂ) (r : ℝ) :
    orbitEntry G S t a (x+c • y) (x+c • y) r -
    orbitEntry G S t a (x-c • y) (x-c • y) r =
      2 * (c * orbitEntry G S t a x y r + star c * star (orbitEntry G S t a x y (-r))) := by
  unfold orbitEntry
  rw [neg_smul,← w.swapped hg ht (r • a)]
  simpa only [w.translated_apply] using Polar.difference (w.translated ht (r • a)) x y c

include h w in
theorem mixed_bound (hg : Gram G) (ht : 0 < t) (a : Three) (x y : D) :
    ‖deriv (orbitEntry G S t a x y) 0‖ ≤
      ‖a‖ * (dissipation G S t x + dissipation G S t y) / 2 := by
  refine (Comparisons.unit_test _ _).mpr fun c hc => ?_
  let k := I * c
  have hk : ‖k‖ = 1 := by simp [k,hc]
  obtain ⟨p,hp,bp⟩ := h.direction t ht (x+k • y) a
  obtain ⟨q,hq,bq⟩ := h.direction t ht (x-k • y) a
  have hd := (h.mixed w ht a x y).hasDerivAt
  have he := ((hd.const_mul k).add ((Polar.reverse_derivative hd).const_mul (star k))).const_mul 2
  have hu := (hp.sub hq).unique (he.congr_of_eventuallyEq
    (Eventually.of_forall (polar w hg ht a x y k)))
  have hs := Polar.real_part (c := c) hu
  have hb := add_le_add ((le_abs_self _).trans bp) ((neg_le_abs _).trans bq)
  rw [← mul_add,h.parallelogram w ht x y k hk] at hb
  linarith

end Tangent
end ChargeLimit.Heat
