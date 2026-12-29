import XuGap.OriginalU05LogIntegralBound851
open Set MeasureTheory Filter Topology
namespace XuGap.NativeSchwartz
theorem originalU05LogFiniteRight851 (r g : ℝ → ℝ) (A B b : ℝ)
    (hb : b ∈ Ioc A B) (bad : Set ℝ) (hbad : bad.Finite)
    (hc : ∀ x ∈ Icc A B, ContinuousAt r x)
    (hr : ∀ x ∈ Icc A B, x ∉ bad → 0 < r x)
    (hd : ∀ x ∈ Icc A B, x ∉ bad → HasDerivAt (fun y => Real.log (r y)) (g x) x)
    (hi : IntervalIntegrable g volume A B) :
    0 < r b := by
  let C := bad \ {b}
  have hC : C.Finite := hbad.diff
  have hCb : b ∈ Cᶜ := by simp [C]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_compl b hCb
  let a := max A (b-ε/2)
  have hab : a < b := max_lt hb.1 (by linarith)
  have hA : A ≤ a := le_max_left _ _
  have hnot (x : ℝ) (hx : x ∈ Ico a b) : x ∉ bad := by
    have hxb : x ∈ Metric.ball b ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
      have hz := (le_max_right A (b-ε/2)).trans hx.1
      linarith
    have hxC := hball hxb
    intro hx'
    exact hxC ⟨hx',fun h => hx.2.ne (by simpa using h)⟩
  have hmem (x : ℝ) (hx : x ∈ Ico a b) : x ∈ Icc A B :=
    ⟨hA.trans hx.1,hx.2.le.trans hb.2⟩
  exact originalU05LogPositiveEdgeFromL1851 r g A B a b hab hA hb.2 (hc b ⟨hb.1.le,hb.2⟩)
    (fun x hx => hr x (hmem x hx) (hnot x hx)) (fun x hx => hc x (hmem x hx))
    (fun x hx => hd x (hmem x ⟨hx.1.le,hx.2⟩) (hnot x ⟨hx.1.le,hx.2⟩)) hi

theorem originalU05LogFiniteExceptions851 (r g : ℝ → ℝ) (A B : ℝ)
    (hAB : A < B) (bad : Set ℝ) (hbad : bad.Finite)
    (hc : ∀ x ∈ Icc A B, ContinuousAt r x)
    (hr : ∀ x ∈ Icc A B, x ∉ bad → 0 < r x)
    (hd : ∀ x ∈ Icc A B, x ∉ bad → HasDerivAt (fun y => Real.log (r y)) (g x) x)
    (hi : IntervalIntegrable g volume A B) :
    ∀ b ∈ Icc A B, 0 < r b := by
  intro b hb
  by_cases h : A < b
  · exact originalU05LogFiniteRight851 r g A B b ⟨h,hb.2⟩ bad hbad hc hr hd hi
  · have hbe : b=A := le_antisymm (le_of_not_gt h) hb.1
    subst b
    let r' : ℝ → ℝ := fun x => r (-x)
    let g' : ℝ → ℝ := fun x => -g (-x)
    let bad' := Neg.neg '' bad
    have hbad' : bad'.Finite := hbad.image _
    have hmem (x : ℝ) (hx : x ∈ Icc (-B) (-A)) : -x ∈ Icc A B := by
      exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hnot (x : ℝ) (hx : x ∉ bad') : -x ∉ bad := by
      intro hx'
      exact hx ⟨-x,hx',by simp⟩
    have hc' : ∀ x ∈ Icc (-B) (-A), ContinuousAt r' x :=
      fun x hx => (hc (-x) (hmem x hx)).comp continuousAt_neg
    have hr' : ∀ x ∈ Icc (-B) (-A), x ∉ bad' → 0 < r' x :=
      fun x hx hnotx => hr (-x) (hmem x hx) (hnot x hnotx)
    have hd' : ∀ x ∈ Icc (-B) (-A), x ∉ bad' →
        HasDerivAt (fun y => Real.log (r' y)) (g' x) x := by
      intro x hx hnotx
      have hh := (hd (-x) (hmem x hx) (hnot x hnotx)).comp x (hasDerivAt_neg x)
      simpa [g',r',mul_neg] using hh
    have hi' : IntervalIntegrable g' volume (-B) (-A) :=
      ((IntervalIntegrable.iff_comp_neg.mp hi).symm).neg
    have hres := originalU05LogFiniteRight851 r' g' (-B) (-A) (-A)
      ⟨by linarith,le_rfl⟩ bad' hbad' hc' hr' hd' hi'
    simpa [r'] using hres
#print axioms originalU05LogFiniteRight851
#print axioms originalU05LogFiniteExceptions851
end XuGap.NativeSchwartz
