import PhysicalSector.SmallBox

/-! An upper bound at every matched fixed side, and a two-sided bound
in the range of SmallBoxes. Only the upper bound enters the pair test. -/
noncomputable section
open Filter Set LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Energy
namespace PhysicalSector

variable {fam : CouplingFamily} {P : Programme} {X : Auxiliary P} {u : Bare fam}
    {w : ℕ → ℕ → ℝ} {c : ℕ → ℕ} {j l k K : ℕ} {C₁ : ℝ}

theorem marked_bounds (lat : Lattices fam j l)
    (spacing : ∀ N, P.tr.a N = (fam.tr fam.lo).a (c N))
    (h : Prices u l K C₁) (m : SmallMatch X w u c k) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      (k < l * K → A ≤ smallVacuum X w i N) ∧ smallVacuum X w i N ≤ B := by
  have size := partitionSize u.formulas partition_holomorphic h.rate h.bound
  obtain ⟨M, up⟩ := h.bound
  obtain ⟨L, lo⟩ := (small_iff size).mpr h.small
  obtain ⟨D, matchbox⟩ := small_change lat spacing h.rate m
  refine ⟨Real.exp (-D) * Real.exp (-L), Real.exp D * Real.exp (M * u.disk.L k ^ 4),
    mul_pos (Real.exp_pos _) (Real.exp_pos _), mul_pos (Real.exp_pos _) (Real.exp_pos _), ?_⟩
  filter_upwards [matchbox] with i hi
  filter_upwards [hi] with N hN
  obtain ⟨y, ⟨hy, _, cost, eq⟩, _⟩ := hN
  have yR : (y : ℂ) ∈ Metric.ball (0 : ℂ) u.disk.R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (u.lo.trans hy.1)]
    exact hy.2.trans_lt (u.disk.hi.trans_lt (by linarith [u.disk.pos]))
  have high := (up k (c N) _ yR).2
  rw [u.disk.FP_eq k (c N) y hy, Complex.norm_real, Real.norm_eq_abs] at high
  have t := (le_abs_self _).trans high
  rw [eq]
  constructor
  · exact fun hk => mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp cost).1) (lo k hk (c N) y hy)
      (Real.exp_pos _).le (Real.exp_pos _).le
  exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp cost).2) t
    (mul_nonneg (Real.exp_pos _).le (positive_family fam y k (c N)).2.le) (Real.exp_pos _).le

/-- A signed comparison for the undivided pair, with any error tending
to zero in the indicated order. No lower bound on the vacuum is needed. -/
def Marked (X : Auxiliary P) (w : ℕ → ℕ → ℝ) (v : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    v i N ≤ Real.exp (-smallScalar X w i N) * (LatticeDag.Xi.pairInt X i N).re + ε

theorem marked_exact {v : ℕ → ℕ → ℂ} (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    0 ≤ (LatticeDag.Xi.pairInt X i N).re ∧
    v i N = (Real.exp (-smallScalar X w i N) : ℂ) * LatticeDag.Xi.pairInt X i N) :
    Marked X w (fun i N => ‖v i N‖) := by
  intro ε hε
  filter_upwards [h] with i hi
  filter_upwards [hi] with N ⟨pos, eq⟩
  have e : LatticeDag.Xi.pairInt X i N = ((LatticeDag.Xi.pairInt X i N).re : ℂ) :=
    Complex.ext rfl (LatticeDag.Xi.pairInt_real X i N)
  rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  nth_rw 1 [e]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg pos]
  exact le_add_of_nonneg_right hε.le

theorem marked_real {v : ℕ → ℕ → ℝ} (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    v i N = Real.exp (-smallScalar X w i N) * (LatticeDag.Xi.pairInt X i N).re) :
    Marked X w v := fun _ hε => h.mono fun _ hi => hi.mono fun _ hn =>
  hn.le.trans (le_add_of_nonneg_right hε.le)

theorem marked_pair {v : ℕ → ℕ → ℝ} {b B : ℝ} (pos : 0 < b) (hB : 0 < B)
    (a : ∀ᶠ i in atTop, ∀ᶠ N in atTop, b ≤ v i N)
    (upper : ∀ᶠ i in atTop, ∀ᶠ N in atTop, smallVacuum X w i N ≤ B)
    (bound : Marked X w v) : LatticeDag.Xi.TwistedPair X := by
  refine ⟨(b/2) / B, div_pos (half_pos pos) hB, ?_⟩
  filter_upwards [a, upper, bound _ (half_pos pos)] with i val vac big
  filter_upwards [val, vac, big] with N hv hZ ht
  refine ⟨magnetic_positive (X.lattice N) _, ?_⟩
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-smallScalar X w i N))
  rw [mul_left_comm]
  calc
    _ ≤ b / 2 / B * B := mul_le_mul_of_nonneg_left hZ (div_pos (half_pos pos) hB).le
    _ = b / 2 := div_mul_cancel₀ _ hB.ne'
    _ ≤ _ := by linarith

#print axioms PhysicalSector.marked_bounds
#print axioms PhysicalSector.Marked
#print axioms PhysicalSector.marked_exact
#print axioms PhysicalSector.marked_real
#print axioms PhysicalSector.marked_pair
end PhysicalSector
