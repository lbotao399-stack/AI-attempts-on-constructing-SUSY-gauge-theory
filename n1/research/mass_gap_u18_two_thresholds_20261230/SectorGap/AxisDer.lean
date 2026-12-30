import SectorGap.AxisEntry

/-!
# Differentiation on the positive axis

The derivative is a shift at the second insertion. Both the coordinate
update and the label update are on the two-element tuple.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Point LatticeDag.Xi

variable {T : Theory} {K : Ker T.L}

theorem deriv_entry (cl : Clauses T K) (V W : T.L) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun t : ℝ => entry K t V W) (entry K d V (T.der 0 W)) d := by
  have pos (t : ℝ) :
      Function.update (axis 0 d) 1 (axis 0 d 1 + t • EuclideanSpace.single 0 (1 : ℝ)) =
        axis 0 (d+t) := by
    funext j
    fin_cases j
    · rfl
    · ext i
      by_cases e : i = 0 <;> simp [axis, timePoint, EuclideanSpace.single_apply, e]
  have lab : Function.update ![V,W] 1 (T.der 0 (![V,W] 1)) = ![V,T.der 0 W] := by
    funext j
    fin_cases j <;> rfl
  have h := cl.der 2 1 ![V,W] _ 0 (apart hd)
  simp only [pos,lab] at h
  have h' : HasDerivAt (fun t : ℝ => entry K (d+t) V W)
      (entry K d V (T.der 0 W)) (d-d) := by rw [sub_self]; exact h
  simpa only [add_sub_cancel] using h'.comp_sub_const d d

theorem constant_entry (cl : Clauses T K) (V W : T.L)
    (h : ∀ d : ℝ, 0 < d → entry K d V (T.der 0 W) = 0) :
    ∃ c : ℂ, ∀ d : ℝ, 0 < d → entry K d V W = c := by
  have z (d : ℝ) (hd : 0 < d) : HasDerivAt (fun t => entry K t V W) 0 d := by
    rw [← h d hd]
    exact deriv_entry cl V W hd
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (f := fun t => entry K t V W) (fun t ht => (z t ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (z _ ht).deriv)

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.deriv_entry
#print axioms SectorGap.AxisTest.constant_entry
