import ScalarCentering.Packet

/-! A root may retain many input labels, possibly on overlapping cells or
different lifts. Determine its restriction to short-period tests directly
from the sum of its translates. -/
namespace ScalarCentering

variable {n m : ℕ} {a b ρ A : ℝ}
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Point → E} {c : Density m E G} {T : (Point → E) → G}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem period_multiple (hg : OnTorus a g) (n : ℕ) : OnTorus (n * a) g := by
  intro u i
  have he := (torus_line hg u i).nat_mul n 0
  simpa [step] using he

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem period_grid_shift (hg : OnTorus a g) (k : Grid n) (u : Point) :
    g (u + site a k) = g u := by
  have hi (s : Finset Axis) : g (u + ∑ i ∈ s, step i (site a k i)) = g u := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [Finset.sum_insert h, add_comm (step i _), ← add_assoc]
      exact (period_multiple hg (k i).val _ i).trans ih
  have he : ∑ i, step i (site a k i) = site a k := by
    simpa only [Pi.zero_apply, sub_zero, zero_add] using split_displacement 0 (site a k)
  rw [← he]
  exact hi _

/-- Original scalar allocation to one representative root and all its
translates, tested on the large torus. No descendant partition is used. -/
def Allocated (n : ℕ) (a b : ℝ) (c : Density m E G) (T : (Point → E) → G) : Prop :=
  ∀ f, OnTorus (n * a) f →
    raw n b c f = ∑ k : Grid n, T (fun u => f (u + site a k))

theorem periodic_raw (hab : a = m * b) (hg : OnTorus a g) :
    raw n b c g = ((n : ℝ)^4) • root b c g := by
  unfold raw root
  rw [tiles_sum (n := n) (m := m)]
  simp only [tiles_site hab, Equiv.symm_apply_apply, period_grid_shift hg,
    Finset.sum_const, Finset.card_univ, grid_card, ← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_pow, ← Finset.smul_sum]
  rw [smul_comm]

theorem allocated_read [NeZero n] (hab : a = m * b) (hr : Allocated n a b c T)
    (hg : OnTorus a g) : root b c g = T g := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have he := hr g (period_multiple hg n)
  simp only [periodic_raw hab hg, period_grid_shift hg, Finset.sum_const,
    Finset.card_univ, grid_card, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow] at he
  exact (smul_right_injective G (pow_ne_zero 4 hn)) he

/-- Pass the physical unit-ball estimate to the exact finite density. -/
theorem allocated_price [NeZero n] (hab : a = m * b) (hr : Allocated n a b c T)
    (hb : ∀ f, OnTorus (n * a) f → (∀ x, ‖f x‖ ≤ 1) →
      (∀ x y, ρ * ‖f y - f x‖ ≤ ‖y - x‖) → ‖T f‖ ≤ A) :
    OneRoot a b ρ A c := by
  intro g hg hs hl
  rw [allocated_read hab hr hg]
  exact hb g (period_multiple hg n) hs hl

end ScalarCentering

#print axioms ScalarCentering.period_multiple
#print axioms ScalarCentering.period_grid_shift
#print axioms ScalarCentering.periodic_raw
#print axioms ScalarCentering.allocated_read
#print axioms ScalarCentering.allocated_price
