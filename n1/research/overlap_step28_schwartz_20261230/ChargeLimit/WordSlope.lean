import ChargeLimit.WordVariation

/-! A one-sided limit of slanted increments cancels the time
variation. The derivative bound therefore loses no factor on
the boundary of the cone. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex

lemma slant_bound (w : ShiftLaw G S) (h : DiagonalTest G S) (ht : 0 < t) (x : D)
    (hs : 0 < s) {a : Three} (ha : ‖a‖ ≤ s) {r : ℝ} (hr : 0 < r) :
    ‖slant G S t x s a r - slant G S t x s 0 r‖ ≤
      (slant G S t x s 0 0).re - (slant G S t x s 0 r).re := by
  have hp := mul_pos hr hs
  have hb : ‖r • a‖ ≤ r*s := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left ha hr.le
  have he := h _ hp _ hb (S (t/2) 0 x)
  rw [w.sandwiched hp (half_pos ht),w.sandwiched hp (half_pos ht),
    w.collapse (half_pos ht),add_halves,add_comm (r*s) t] at he
  simpa [slant] using he

namespace FirstOrder
variable {L : Four →L[ℝ] ℂ} {x : D} (h : FirstOrder G S t x L)
    (w : ShiftLaw G S) (b : DiagonalTest G S)
include h w b

lemma speed (ht : 0 < t) (hs : 0 < s) {a : Three} (ha : ‖a‖ ≤ s) :
    ‖L (locate a)‖ ≤ s * dissipation G S t x := by
  have he := slope_comparison (h s a) (h s 0) (by simp [slant])
    (fun r hr => slant_bound w b ht x hs ha hr)
  have htick : tick s = s • tick 1 := by simpa using tick_mul s 1
  rw [locate_zero,add_zero,map_add,add_sub_cancel_left,htick,map_smul,
    real_smul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at he
  rwa [h.dissipation_eq,mul_neg]

lemma positive (ht : 0 < t) : 0 ≤ dissipation G S t x := by
  simpa using h.speed w b ht one_pos (a:=0) (by simp)

lemma bound (ht : 0 < t) (a : Three) : ‖L (locate a)‖ ≤ ‖a‖ * dissipation G S t x := by
  by_cases ha : a = 0
  · simp [ha]
  exact h.speed w b ht (norm_pos_iff.mpr ha) le_rfl

end FirstOrder

namespace ShiftLaw
variable (w : ShiftLaw G S) (hg : Gram G)
include w hg

theorem variations (h : StepTest G S) (ht : 0 < t) (x : D) :
    ∃ L, FirstOrder G S t x L ∧ 0 ≤ dissipation G S t x ∧
      ∀ a, ‖L (locate a)‖ ≤ ‖a‖ * dissipation G S t x := by
  obtain ⟨L,he⟩ := (w.evolution hg.carrier h).first_order ht x
  have hb := (w.diagonal_iff hg.carrier).mp h
  exact ⟨L,he,he.positive w hb ht,he.bound w hb ht⟩

theorem tangent_iff : StepTest G S ↔ Tangent G S := by
  refine ⟨fun h => ?_,fun h => h.step w hg⟩
  constructor
  · intro t ht x
    obtain ⟨L,he,_⟩ := w.variations hg h ht x
    exact he.time.differentiableAt
  · intro t ht x
    obtain ⟨L,_,hp,_⟩ := w.variations hg h ht x
    exact hp
  intro t ht x a
  obtain ⟨L,he,_,hb⟩ := w.variations hg h ht x
  exact ⟨(L (locate a)).im,he.imaginary w hg ht a ▸ he.space a,
    (abs_im_le_norm _).trans (hb a)⟩

end ShiftLaw
end ChargeLimit.Heat
