import ChargeLimit.MixedTangent

/-! Tangent positivity suffices for the finite Euclidean difference
test. The estimate along the whole spatial segment uses only a
zero-displacement test on translated finite sums. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex

namespace Tangent
variable (h : Tangent G S) (w : ShiftLaw G S)
include h w

theorem shifted (hg : Gram G) (hs : 0 < s) (ht : 0 < t) (a : Three) (x : D) (r : ℝ) :
    ∃ d : ℂ, HasDerivAt (orbitEntry G S (s+(t+t)) a x x) d r ∧
      ‖d‖ ≤ ‖a‖ * dissipation G S (s+(t+t)) x := by
  let M := orbitEntry G S s a (S t 0 x) (S t (r • a) x)
  have hd : HasDerivAt M (deriv M 0) (r-r) := by
    rw [sub_self]
    exact (h.mixed w hs a _ _).hasDerivAt
  refine ⟨deriv M 0,?_,?_⟩
  · apply (hd.comp_sub_const r r).congr_of_eventuallyEq
    refine Eventually.of_forall fun u => ?_
    dsimp only [M,orbitEntry]
    rw [w.sandwiched hs ht,sub_zero,← add_smul,sub_add_cancel]
  · have hb := h.mixed_bound w hg hs a (S t 0 x) (S t (r • a) x)
    rw [h.translated_time w hs ht,h.translated_time w hs ht,
      ← two_mul,mul_left_comm,mul_div_cancel_left₀ _ two_ne_zero] at hb
    exact hb

theorem gradient (hg : Gram G) (ht : 0 < t) (a : Three) (x : D) (r : ℝ) :
    DifferentiableAt ℝ (orbitEntry G S t a x x) r ∧
      ‖deriv (orbitEntry G S t a x x) r‖ ≤ ‖a‖ * dissipation G S t x := by
  have hd := h.shifted w hg (half_pos ht) (half_pos (half_pos ht)) a x r
  rw [add_halves,add_halves] at hd
  obtain ⟨d,hd,hb⟩ := hd
  exact ⟨hd.differentiableAt,hd.deriv ▸ hb⟩

theorem spatial (hg : Gram G) (ht : 0 < t) (a : Three) (x : D) :
    ‖G x (S t a x) - G x (S t 0 x)‖ ≤ ‖a‖ * dissipation G S t x := by
  have he := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (h.gradient w hg ht a x r).1)
    (fun r _ => (h.gradient w hg ht a x r).2) (mem_univ 0) (mem_univ 1)
  simpa [orbitEntry] using he

theorem step (hg : Gram G) : StepTest G S := by
  refine (w.diagonal_iff hg.carrier).mpr fun t ht a ha x => ?_
  exact (h.spatial w hg ht a x).trans ((mul_le_mul_of_nonneg_right ha
    (h.positive t ht x)).trans (w.energy hg.carrier ht x (h.temporal ht x)))

end Tangent
end ChargeLimit.Heat
