import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! A smooth right half-line jet extends across zero when its values there
are realized by a smooth function on the line. -/
namespace Paper.ConnectedCutoff
open scoped ContDiff

theorem gram_glue (f : ℕ → ℝ → ℝ)
    (hc : ∀ n, ContinuousOn (f n) (Set.Ici 0))
    (hd : ∀ n x, 0 ≤ x → HasDerivWithinAt (f n) (f (n+1) x) (Set.Ici 0) x)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hj : ∀ n, iteratedDeriv n g 0 = f n 0) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ x, 0 ≤ x → h x = f 0 x := by
  let H (n : ℕ) (x : ℝ) := if 0 ≤ x then f n x else iteratedDeriv n g x
  have hr (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : H n x = f n x := if_pos hx
  have hl (n : ℕ) (x : ℝ) (hx : x ≤ 0) : H n x = iteratedDeriv n g x := by
    rcases hx.eq_or_lt with rfl | h
    · exact (hr n 0 le_rfl).trans (hj n).symm
    · exact if_neg (not_le_of_gt h)
  have hR (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
      HasDerivWithinAt (H n) (H (n+1) x) (Set.Ici 0) x := by
    rw [hr _ _ hx]
    exact (hd n x hx).congr_of_mem (hr n) hx
  have hL (n : ℕ) (x : ℝ) (hx : x ≤ 0) :
      HasDerivWithinAt (H n) (H (n+1) x) (Set.Iic 0) x := by
    rw [hl _ _ hx,iteratedDeriv_succ]
    have hdg := (contDiff_iff_iteratedDeriv.mp hg).2 n (ENat.coe_lt_top n) x
    exact hdg.hasDerivAt.hasDerivWithinAt.congr_of_mem (hl n) hx
  have hD (n : ℕ) (x : ℝ) : HasDerivAt (H n) (H (n+1) x) x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact (hL n x hx.le).hasDerivAt (Iic_mem_nhds hx)
    · simpa only [Set.Iic_union_Ici,hasDerivWithinAt_univ] using
        (hL n 0 le_rfl).union (hR n 0 le_rfl)
    · exact (hR n x hx.le).hasDerivAt (Ici_mem_nhds hx)
  have he (n : ℕ) : iteratedDeriv n (H 0) = H n := by
    induction n with
    | zero => exact iteratedDeriv_zero
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun x => (hD n x).deriv
  refine ⟨H 0,?_,hr 0⟩
  apply contDiff_iff_iteratedDeriv.mpr
  constructor
  · intro n hn
    rw [he]
    have cg := (contDiff_iff_iteratedDeriv.mp hg).1 n hn
    have cl : ContinuousOn (H n) (Set.Iic 0) := cg.continuousOn.congr (hl n)
    have cr : ContinuousOn (H n) (Set.Ici 0) := (hc n).congr (hr n)
    simpa only [Set.Iic_union_Ici,continuousOn_univ] using
      cl.union_of_isClosed cr isClosed_Iic isClosed_Ici
  · intro n _
    rw [he]
    exact fun x => (hD n x).differentiableAt

end Paper.ConnectedCutoff
