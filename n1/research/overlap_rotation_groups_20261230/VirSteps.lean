import VirClaim

/-!
# Independence of equal-step subdivisions in a monoid
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {G : Type} [Monoid G] {s : ℝ} {u : ℝ → G}

theorem small (p : 0 < s) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ |t / n| < s := by
  have a := (tendsto_const_div_atTop_nhds_zero_nat t).abs
  rw [abs_zero] at a
  exact (eventually_gt_atTop 0).and (a.eventually (gt_mem_nhds p))

theorem repeat_local (a : Subdivision s u) (x : ℝ) (n : ℕ)
    (h : |(n:ℝ)*x| < s) : u ((n:ℝ)*x) = (u x)^n := by
  induction n with
  | zero => simp [a.zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at h ⊢
    have c : |(n:ℝ)*x| + |x| < s := by
      rw [← one_mul x, ← mul_assoc, mul_one, ← add_mul] at h
      rw [abs_mul,abs_of_nonneg (by positivity),add_mul,one_mul] at h
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
      exact h
    have m : |(n:ℝ)*x| < s := by linarith [abs_nonneg x]
    rw [a.add _ _ m (by linarith [abs_nonneg ((n:ℝ)*x)]) h,ih m,pow_succ]

theorem refine_step (a : Subdivision s u) (t : ℝ) {n m : ℕ}
    (b : 0 < n ∧ |t/n| < s) (c : 0 < m) :
    (u (t/n)) ^ n = (u (t/(n*m:ℕ))) ^ (n*m) := by
  have e : (m:ℝ)*(t/(n*m:ℕ)) = t/n := by
    rw [Nat.cast_mul]
    have i : (0:ℝ) < n := by exact_mod_cast b.1
    have j : (0:ℝ) < m := by exact_mod_cast c
    field_simp
    ring
  rw [Nat.mul_comm n m,pow_mul, Nat.mul_comm m n,
    ← repeat_local a _ m (by rw [e];exact b.2),e]

#print axioms VirtualRotation.small
#print axioms VirtualRotation.repeat_local
#print axioms VirtualRotation.refine_step
end VirtualRotation
