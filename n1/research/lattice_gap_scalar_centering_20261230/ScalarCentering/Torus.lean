import ScalarCentering.Space

/-! Reindex the actual four-dimensional uniform grid, including its seam. -/
namespace ScalarCentering
open Function

variable {E : Type*} {a : ℝ} {n : ℕ}

def OnTorus (d : ℝ) (f : Point → E) : Prop :=
  ∀ x i, f (x + step i d) = f x

theorem step_add (i : Axis) (t r : ℝ) : step i (t + r) = step i t + step i r :=
  Pi.single_add (f := fun _ : Axis => ℝ) i t r

theorem torus_line {d : ℝ} {f : Point → E} (hp : OnTorus d f) (x : Point) (i : Axis) :
    Periodic (fun t => f (x + step i t)) d := by
  intro t
  simpa only [step_add, ← add_assoc] using hp (x + step i t) i

/-- The wrap displaces a site by exactly one box length or zero. -/
theorem site_shift (k : Grid (n+1)) (i : Axis) (a : ℝ) :
    site a k + step i a = site a (k + Pi.single i 1) +
      (if k i = Fin.last n then step i (((n+1 : ℕ) : ℝ) * a) else 0) := by
  ext j
  by_cases h : j = i
  · subst j
    by_cases hk : k i = Fin.last n
    · simp [site, step, hk, Fin.val_add_one]
      ring
    · simp [site, step, hk, Fin.val_add_one]
      ring
  · split <;> simp [site, step, Pi.single_eq_of_ne h]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def gridSum (n : ℕ) (a : ℝ) (f : Point → E) (x : Point) : E :=
  (a ^ 4) • ∑ k : Grid n, f (x + site a k)

theorem grid_period [NeZero n] {f : Point → E} (hp : OnTorus (n * a) f) :
    OnTorus a (gridSum n a f) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    intro x i
    unfold gridSum
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single i (1 : Fin (n+1)))) _ _ ?_
    intro k
    change f (x + step i a + site a k) = f (x + site a (k + Pi.single i 1))
    rw [add_right_comm, add_assoc, site_shift, ← add_assoc]
    split
    · exact hp _ _
    · rw [add_zero]

/-- Pure derivatives pass through the finite translated sum. -/
theorem grid_derivative {f v : Point → E} (i : Axis)
    (hd : ∀ x t, HasDerivAt (fun s => f (x + step i s)) (v (x + step i t)) t)
    (n : ℕ) (a : ℝ) (x : Point) (t : ℝ) :
    HasDerivAt (fun s => gridSum n a f (x + step i s))
      (gridSum n a v (x + step i t)) t := by
  unfold gridSum
  apply HasDerivAt.const_smul
  apply HasDerivAt.sum
  intro k _
  simpa only [add_right_comm x (site a k)] using hd (x + site a k) t

end ScalarCentering

#print axioms ScalarCentering.step_add
#print axioms ScalarCentering.torus_line
#print axioms ScalarCentering.site_shift
#print axioms ScalarCentering.grid_period
#print axioms ScalarCentering.grid_derivative
