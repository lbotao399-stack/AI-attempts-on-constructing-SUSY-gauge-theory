import XuGap.Sprint80Boxes
import XuGap.OriginalU05RatioPositiveInduction851
import XuGap.OriginalU05RatioDerivative851

/-! # One positive P/A ratio and its primitive on the full interval -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace XuGap.Sprint80.Boxes

variable (B : Boxes)

/-- Conditions on the extended fixed-period ratio. The bound for the initial
periods is uniform in cutoff shift. The finite bad set for a nontrivial
ratio may be enlarged by its zeros. -/
structure Ratio : Prop where
  deriv : ∀ i l x, x ∈ B.I → HasDerivAt (B.r i l) (B.dr i l x) x
  continuous : ∀ i l, ContinuousOn (B.dr i l) B.I
  le_one : ∀ i l x, x ∈ B.I → B.r i l x ≤ 1
  isolated : ∀ i l, (∃ x ∈ B.I, 0 < B.r i l x) →
    {x ∈ B.I | B.r i l x ≤ 0}.Finite
  initial : ∀ i < B.k, ∃ d : ℝ, 0 < d ∧ ∀ l x, x ∈ B.I → d ≤ B.r i l x
  trace : ∀ i l x, x ∈ B.I → x ∉ B.bad i l → 0 < B.r i l x →
    B.dr i l x = -4 * B.κ i l x * vol i * B.e i l x * B.r i l x

/-- Only the larger box's argument must lie in J. -/
def Shift : Prop := ∀ i l x, x ∈ B.J →
  ∃ y ∈ Icc (x-B.c) (x-1), B.r (i+B.k) l x = B.r i (l+1) y

structure Source : Prop extends B.Estimates, B.Ratio where
  shift : B.Shift

namespace Source

variable {B} (h : B.Source)
include h

theorem move (i l : ℕ) (x : ℝ) (hx : x ∈ B.J) :
    ∃ y, 0 ≤ y ∧ y ≤ x ∧ B.r (i+B.k) l x = B.r i (l+1) y := by
  obtain ⟨y, hy, heq⟩ := h.shift i l x hx
  exact ⟨y, (sub_nonneg.mpr hx.1).trans hy.1, hy.2.trans (sub_le_self _ zero_le_one), heq⟩

theorem positive : ∀ i l x, x ∈ B.I → 0 < B.r i l x := by
  have hT := B.c_nonneg.trans_lt B.hT
  let g : Family := fun i l x => -4 * vol i * (B.κ i l x * B.e i l x)
  refine NativeSchwartz.originalU05RatioPositiveInduction851 B.r g 0 B.T hT B.k B.hk
    (fun i l x hx => (h.deriv i l x hx).continuousAt) ?_ ?_ ?_ ?_
  · intro i l hw
    refine ⟨B.bad i l ∪ {x ∈ B.I | B.r i l x ≤ 0},
      (B.finite i l).union (h.isolated i l hw), ?_⟩
    intro x hx hn
    have hr : 0 < B.r i l x := lt_of_not_ge (fun hneg => hn (.inr ⟨hx,hneg⟩))
    refine ⟨hr, ?_⟩
    have hd := (h.deriv i l x hx).log hr.ne'
    rw [h.trace i l x hx (fun hb => hn (.inl hb)) hr, mul_div_cancel_right₀ _ hr.ne'] at hd
    convert hd using 1
    unfold g
    ring
  · intro i l
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      ((h.weighted i l (h.energy i l)).const_mul (-4 * vol i))
  · intro i hi l
    obtain ⟨d, hd, hb⟩ := h.initial i hi
    exact ⟨0, left_mem_Icc.mpr hT.le, hd.trans_le (hb l 0 (left_mem_Icc.mpr hT.le))⟩
  · intro i l hi
    have hc : B.c ∈ B.J := left_mem_Icc.mpr B.hT.le
    obtain ⟨y, hy, hyc, heq⟩ := h.move (i-B.k) l B.c hc
    rw [Nat.sub_add_cancel hi] at heq
    exact ⟨B.c, y, B.sub hc, ⟨hy,hyc.trans B.hT.le⟩, heq⟩

theorem continuousV (i l : ℕ) : ContinuousOn (B.v i l) B.I := by
  intro x hx
  exact (((h.deriv i l x hx).continuousAt.log (h.positive i l x hx).ne').neg.div_const
    (vol i)).continuousWithinAt

theorem primitive (i l : ℕ) (y x : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ B.T) :
    B.v i l x - B.v i l y = ∫ z in y..x, 4 * B.κ i l z * B.e i l z := by
  let w := fun z => -(B.dr i l z / B.r i l z) / vol i
  have hrc : ContinuousOn (B.r i l) B.I :=
    fun z hz => (h.deriv i l z hz).continuousAt.continuousWithinAt
  have hw : ContinuousOn w B.I :=
    ((h.continuous i l).div hrc (fun z hz => (h.positive i l z hz).ne')).neg.div_const _
  have hd (z : ℝ) (hz : z ∈ B.I) : HasDerivAt (B.v i l) (w z) z :=
    ((h.deriv i l z hz).log (h.positive i l z hz).ne').neg.div_const _
  refine NativeSchwartz.originalU05LogPrimitive851 (B.v i l) w
    (fun z => 4 * B.κ i l z * B.e i l z) 0 B.T (B.bad i l) (B.finite i l)
    hw hd ?_ y x hy hyx hx
  intro z hz hn
  have hr := h.positive i l z hz
  have hdz := h.deriv i l z hz
  rw [h.trace i l z hz hn hr] at hdz
  exact (hd z hz).unique (NativeSchwartz.originalU05RatioTraceLog851
    (B.r i l) z (B.κ i l z) (vol i) (B.e i l z) hr (vol_pos i).ne' hdz)

theorem atPoint (i l : ℕ) (x : ℝ) (hx : x ∈ B.J) : B.v i l x ≤ B.u i l :=
  le_csSup (isCompact_Icc.bddAbove_image ((h.continuousV i l).mono B.sub)) ⟨x,hx,rfl⟩

theorem v_nn (i l : ℕ) (x : ℝ) (hx : x ∈ B.J) : 0 ≤ B.v i l x :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (h.positive i l x (B.sub hx)).le
    (h.le_one i l x (B.sub hx)))) (vol_pos i).le

theorem u_nn (i l : ℕ) : 0 ≤ B.u i l :=
  have ht : B.T ∈ B.J := right_mem_Icc.mpr B.hT.le
  (h.v_nn i l B.T ht).trans (h.atPoint i l B.T ht)

theorem base (i : ℕ) (hi : i < B.k) : ∃ d : ℝ, ∀ l, B.u i l ≤ d := by
  obtain ⟨d, hd, hb⟩ := h.initial i hi
  refine ⟨-Real.log d / vol i, fun l => csSup_le ((nonempty_Icc.mpr B.hT.le).image _) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hd (hb l x (B.sub hx))))
    (vol_pos i).le

end Source
end XuGap.Sprint80.Boxes

#print axioms XuGap.Sprint80.Boxes.Source.move
#print axioms XuGap.Sprint80.Boxes.Source.positive
#print axioms XuGap.Sprint80.Boxes.Source.continuousV
#print axioms XuGap.Sprint80.Boxes.Source.primitive
#print axioms XuGap.Sprint80.Boxes.Source.atPoint
#print axioms XuGap.Sprint80.Boxes.Source.v_nn
#print axioms XuGap.Sprint80.Boxes.Source.u_nn
#print axioms XuGap.Sprint80.Boxes.Source.base
