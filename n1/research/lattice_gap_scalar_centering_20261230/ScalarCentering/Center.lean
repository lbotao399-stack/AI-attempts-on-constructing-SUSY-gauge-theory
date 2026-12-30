import ScalarCentering.Profiles
import ScalarCentering.Residues

namespace ScalarCentering

variable {n m : ℕ} {a b B : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def fineTotal (p : ℕ) (b : ℝ) (f : Point → E) : E :=
  (b ^ 4) • ∑ y : Grid p, f (site b y)

noncomputable def centered (n m : ℕ) (a b : ℝ) (f : Point → E) (x : Point) : E :=
  gridSum n a f x - fineTotal (n*m) b f

/-- At finite cutoff the correct constant is exactly the mean of the
periodization evaluated at the actual fine offsets. -/
theorem exact_center [NeZero m] (hab : a = m * b) (f : Point → E) :
    mean (fun r : Grid m => gridSum n a f (site b r)) = fineTotal (n*m) b f := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  unfold mean fineTotal gridSum
  rw [tiles_sum (n := n) (m := m), ← Finset.smul_sum, smul_smul,
    show ((m : ℝ) ^ 4)⁻¹ * a ^ 4 = b ^ 4 by rw [hab, mul_pow, inv_mul_cancel_left₀
      (pow_ne_zero 4 hm)]]
  simp only [tiles_site hab]

theorem center_period [NeZero n] {f : Point → E} (hp : OnTorus (n * a) f) :
    OnTorus a (centered n m a b f) := by
  intro x i
  unfold centered
  rw [grid_period hp]

theorem center_sup [NeZero m] (hab : a = m * b) {f : Point → E}
    (hB : 0 ≤ B) (hv : Variation a B (gridSum n a f)) (x : Point) :
    ‖centered n m a b f x‖ ≤ B * a := by
  let R (r : Grid m) := gridSum n a f x - gridSum n a f (site b r)
  have he : mean R = centered n m a b f x := by
    unfold R centered
    rw [mean_sub (fun _ => gridSum n a f x) (fun r : Grid m => gridSum n a f (site b r)),
      mean_const, exact_center hab]
  rw [← he]
  exact mean_bound (fun r => (hv _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hB))

theorem center_lip {f : Point → E} (hB : 0 ≤ B)
    (hv : Variation a B (gridSum n a f)) (x y : Point) :
    ‖centered n m a b f y - centered n m a b f x‖ ≤ B * ‖y - x‖ := by
  unfold centered
  rw [sub_sub_sub_cancel_right]
  exact (hv _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hB)

end ScalarCentering

#print axioms ScalarCentering.exact_center
#print axioms ScalarCentering.center_period
#print axioms ScalarCentering.center_sup
#print axioms ScalarCentering.center_lip
