import TargetFree.Reflection

/-! The mixed derivative of the Maxwell scalar covariance away from the diagonal.
The coordinate argument is the displacement of the two insertions. -/

namespace TargetFree
open Matrix
noncomputable section
open Filter
open scoped Topology

def move (x : Axis → ℝ) (i : Axis) (t : ℝ) (j : Axis) : ℝ :=
  x j + t * (if i = j then 1 else 0)

theorem move_at (x : Axis → ℝ) (i : Axis) : move x i 0 = x := by
  ext j
  simp [move]

theorem move_deriv (x : Axis → ℝ) (i j : Axis) :
    HasDerivAt (fun t => move x i t j) (if i = j then 1 else 0) 0 := by
  simpa [move] using (((hasDerivAt_id' (0 : ℝ)).mul_const
    (if i = j then (1 : ℝ) else 0)).const_add (x j))

theorem radius_deriv (x : Axis → ℝ) (i : Axis) :
    HasDerivAt (fun t => sqr (move x i t)) (2 * x i) 0 := by
  have h (j : Axis) :
      HasDerivAt (fun t => (move x i t j)^2) (if i = j then 2 * x j else 0) 0 := by
    simpa [move_at] using (move_deriv x i j).fun_pow 2
  simpa [sqr] using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => h j)

def green (c : ℝ) (x : Axis → ℝ) : ℝ := c / sqr x

def negative (c : ℝ) (x : Axis → ℝ) (i : Axis) : ℝ :=
  -deriv (fun t => green c (move x i t)) 0

theorem negative_eq {x : Axis → ℝ} (hx : x ≠ 0) (c : ℝ) (i : Axis) :
    negative c x i = 2 * c * x i / (sqr x)^2 := by
  have h := (hasDerivAt_const (0 : ℝ) c).fun_div (radius_deriv x i)
    (by rw [move_at]; exact (sqr_pos hx).ne')
  unfold negative green
  rw [h.deriv,move_at]
  ring

def mixed (c : ℝ) (x : Axis → ℝ) (i j : Axis) : ℝ :=
  deriv (fun t => negative c (move x j t) i) 0

theorem mixed_eq {x : Axis → ℝ} (hx : x ≠ 0) (c : ℝ) (i j : Axis) :
    mixed c x i j = 2 * c / (sqr x)^2 *
      ((if i = j then 1 else 0) - 4 * (x i * x j / sqr x)) := by
  have hr := (sqr_pos hx).ne'
  have h := ((move_deriv x j i).const_mul (2 * c)).fun_div
    ((radius_deriv x j).fun_pow 2) (by rw [move_at]; exact pow_ne_zero _ hr)
  have e : ∀ᶠ t : ℝ in 𝓝 0, move x j t ≠ 0 := by
    have a : ContinuousAt (move x j) 0 := continuousAt_pi.mpr fun k => (move_deriv x j k).continuousAt
    exact a.eventually_ne (by rw [move_at]; exact hx)
  have b := h.congr_of_eventuallyEq (f₁ := fun t => negative c (move x j t) i)
    (e.mono fun _ t => negative_eq t c i)
  rw [mixed,b.deriv,move_at]
  simp only [eq_comm (a := j) (b := i),show 2 - 1 = (1 : ℕ) by rfl, pow_one]
  push_cast
  field_simp
  ring

end
end TargetFree

#print axioms TargetFree.move
#print axioms TargetFree.move_at
#print axioms TargetFree.move_deriv
#print axioms TargetFree.radius_deriv
#print axioms TargetFree.green
#print axioms TargetFree.negative
#print axioms TargetFree.negative_eq
#print axioms TargetFree.mixed
#print axioms TargetFree.mixed_eq
