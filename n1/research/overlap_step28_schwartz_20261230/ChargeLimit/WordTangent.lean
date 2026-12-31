import ChargeLimit.ShiftPairing

/-! Positive-heat first derivatives at zero spatial displacement.
Both tests are diagonal on finite sums. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex

def dissipation (G : Entries D) (S : ℝ → Three → D → D) (t : ℝ) (x : D) :=
  -deriv (heatEntry G S x) t

def orbitEntry (G : Entries D) (S : ℝ → Three → D → D) (t : ℝ) (a : Three)
    (x y : D) (r : ℝ) := G x (S t (r • a) y)

structure Tangent (G : Entries D) (S : ℝ → Three → D → D) : Prop where
  time : ∀ t, 0 < t → ∀ x, DifferentiableAt ℝ (heatEntry G S x) t
  positive : ∀ t, 0 < t → ∀ x, 0 ≤ dissipation G S t x
  direction : ∀ t, 0 < t → ∀ x a, ∃ p : ℝ,
    HasDerivAt (orbitEntry G S t a x x) (I * p) 0 ∧ |p| ≤ ‖a‖ * dissipation G S t x

namespace Tangent
variable (h : Tangent G S)
include h

lemma temporal (ht : 0 < t) (x : D) :
    HasDerivAt (heatEntry G S x) (-dissipation G S t x) t := by
  rw [dissipation,neg_neg]
  exact (h.time t ht x).hasDerivAt

lemma diagonal (ht : 0 < t) (a : Three) (x : D) :
    DifferentiableAt ℝ (orbitEntry G S t a x x) 0 := by
  obtain ⟨_,hd,_⟩ := h.direction t ht x a
  exact hd.differentiableAt

lemma mixed (w : ShiftLaw G S) (ht : 0 < t) (a : Three) (x y : D) :
    DifferentiableAt ℝ (orbitEntry G S t a x y) 0 := by
  let F (v : D) := orbitEntry G S t a v v
  have he : orbitEntry G S t a x y = fun r =>
      ((F (x+y) r - F (x-y) r) - I * (F (x+I • y) r - F (x-I • y) r)) / 4 := by
    funext r
    unfold F orbitEntry
    simpa only [w.translated_apply] using Polar.mixed (w.translated ht (r • a)) x y
  rw [he]
  exact (((h.diagonal ht a _).sub (h.diagonal ht a _)).sub
    (((h.diagonal ht a _).sub (h.diagonal ht a _)).const_mul I)).div_const _

lemma translated_time (w : ShiftLaw G S) (hs : 0 < s) (ht : 0 < t) (a : Three) (x : D) :
    dissipation G S s (S t a x) = dissipation G S (s+(t+t)) x := by
  have hh := (h.temporal (add_pos hs (add_pos ht ht)) x).comp_add_const s (t+t)
  apply neg_injective
  apply (h.temporal hs (S t a x)).unique
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with q hq
  simp only [heatEntry,w.sandwiched hq ht,zero_add,sub_self]

lemma parallelogram (w : ShiftLaw G S) (hs : 0 < s) (u v : D) (c : ℂ) (hc : ‖c‖ = 1) :
    dissipation G S s (u+c • v) + dissipation G S s (u-c • v) =
      2 * (dissipation G S s u + dissipation G S s v) := by
  have he := (h.temporal hs (u+c • v)).add (h.temporal hs (u-c • v))
  have hd := ((h.temporal hs u).add (h.temporal hs v)).const_mul 2
  have hu : -(dissipation G S s (u+c • v)) + -(dissipation G S s (u-c • v)) =
      2 * (-dissipation G S s u + -dissipation G S s v) := by
    apply he.unique
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with t ht
    have hm := congrArg Complex.re (Polar.sum (w.translated ht 0) u v c hc)
    simpa [heatEntry,w.translated_apply] using hm
  linarith

end Tangent
end ChargeLimit.Heat
