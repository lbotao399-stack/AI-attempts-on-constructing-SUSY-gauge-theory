import VirSteps

/-!
# Continuation of a local real one-parameter law by equal subdivisions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {G : Type} [Monoid G] {s : ℝ} {u : ℝ → G}

theorem unique_step (f : ℝ → G) (z : f 0 = 1) (a : ∀ x y, f (x+y) = f x * f y)
    (t : ℝ) (n : ℕ) (j : 0 < n) : f t = (f (t/n)) ^ n := by
  have b (m : ℕ) : f (m*(t/n)) = (f (t/n)) ^ m := by
    induction m with
    | zero => simp [z]
    | succ m h => rw [Nat.cast_succ,add_mul,one_mul,a,h,pow_succ]
  simpa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr j.ne' : (n:ℝ) ≠ 0)] using b n

theorem globalize : SubdivisionClaim := by
  intro G _ s u a
  choose k h using fun x => (small a.pos x).exists
  let v (x : ℝ) := (u (x/(k x)))^(k x)
  have eq (x : ℝ) (n : ℕ) (b : 0 < n ∧ |x/n| < s) : v x = (u (x/n)) ^ n := by
    unfold v
    rw [refine_step a _ (h x) b.1, refine_step a x b (h x).1,Nat.mul_comm (k x) n]
  have r (x) (l : |x| < s) : v x = u x := by
    simpa using eq x 1 (by simpa using l)
  have m (x y) : v (x+y) = v x * v y := by
    obtain ⟨n,b,c,d⟩ := ((small a.pos x).and
      ((small a.pos y).and (small a.pos (x+y)))).exists
    have i : |x/n+y/n| < s := by rw [← add_div];exact d.2
    have j : Commute (u (x/n)) (u (y/n)) := by
      change u _ * u _ = u _ * u _
      rw [← a.add _ _ b.2 c.2 i, add_comm, a.add _ _ c.2 b.2 (by rw [add_comm];exact i)]
    rw [eq x n b,eq y n c,eq _ n d,add_div,a.add _ _ b.2 c.2 i,j.mul_pow]
  refine ⟨v,⟨(r 0 (by simpa using a.pos)).trans a.zero,m,r⟩,?_⟩
  rintro f ⟨z,b,e⟩
  funext x
  rw [unique_step f z b x (k x) (h x).1,e _ (h x).2]

#print axioms VirtualRotation.unique_step
#print axioms VirtualRotation.globalize
end VirtualRotation
