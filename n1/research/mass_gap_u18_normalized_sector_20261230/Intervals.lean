import Mathlib

/-! A marked measurement can succeed at a different coupling on each
lattice. Keep one interval for all sufficiently late measurements on
a common pair of subsequences. No complex continuation is used. -/
noncomputable section
open Filter Set
namespace PhysicalSector

theorem common_colour {Y : Type} {K : Set Y} (finite : K.Finite) {H : ℕ → ℕ → Y → Prop}
    (h : ∀ m : ℕ, ∃ I : Finset ℕ, (∀ i ∈ I, m ≤ i) ∧
      ∀ᶠ N in atTop, ∃ i ∈ I, ∃ y ∈ K, H i N y) :
    ∃ y ∈ K, ∃ p r : ℕ → ℕ, StrictMono p ∧ StrictMono r ∧
      ∀ i N, i ≤ N → H (p i) (r N) y := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have le : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have one (m : ℕ) : ∃ i ≥ m, ∃ y ∈ K, ∀ᶠ N in u, H i N y := by
    obtain ⟨I, hi, freq⟩ := h m
    obtain ⟨i, mem, f⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u)
      (P := fun i N => ∃ y ∈ K, H i N y) I.finite_toSet).mp (freq.filter_mono le)
    exact ⟨i, hi i mem, (Ultrafilter.eventually_exists_mem_iff (f := u)
      (P := fun y N => H i N y) finite).mp f⟩
  have v : ∀ᶠ m in u, ∃ y ∈ K, ∃ i ≥ m, ∀ᶠ N in u, H i N y := by
    refine Eventually.of_forall fun m => ?_
    obtain ⟨i, hi, y, ye, good⟩ := one m
    exact ⟨y, ye, i, hi, good⟩
  obtain ⟨y, hy, many⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u)
    (P := fun y m => ∃ i ≥ m, ∀ᶠ N in u, H i N y) finite).mp v
  have rows : ∃ᶠ i in atTop, ∀ᶠ N in u, H i N y := by
    refine frequently_atTop.mpr fun m => ?_
    obtain ⟨k, hk, i, hi, hN⟩ := (((eventually_ge_atTop m).filter_mono le).and many).exists
    exact ⟨i, hk.trans hi, hN⟩
  obtain ⟨p, hp, e⟩ := extraction_of_frequently_atTop rows
  have a (k : ℕ) : ∃ᶠ N in atTop, ∀ i ∈ Finset.range (k+1), H (p i) N y := by
    have t : ∀ᶠ N in u, ∀ i ∈ Finset.range (k+1), H (p i) N y :=
      (eventually_all_finset _).mpr fun i _ => e i
    exact t.frequently.filter_mono le
  obtain ⟨r, hr, h⟩ := extraction_forall_of_frequently a
  exact ⟨y, hy, p, r, hp, hr, fun i N hi => h N i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

/-- The test is one-sided. The site x can be either endpoint.
The radius and the lower margin must be independent of both indices. -/
def RealSamples (I : Set ℝ) (H : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ b > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ m : ℕ, ∃ J : Finset ℕ, (∀ i ∈ J, m ≤ i) ∧
    ∀ᶠ N in atTop, ∃ i ∈ J, ∃ x ∈ I, ∀ z ∈ I, dist z x < ρ → b ≤ H i N z

theorem subinterval {a b y ρ : ℝ} (lt : a < b) (hy : y ∈ Icc a b) (pos : 0 < ρ) :
    ∃ c d : ℝ, c < d ∧ Icc c d ⊆ Icc a b ∧ ∀ x ∈ Icc c d, dist x y < ρ := by
  by_cases e : y = a
  · subst y
    refine ⟨a, min b (a+ρ/2), lt_min lt (by linarith), Icc_subset_Icc le_rfl (min_le_left _ _), ?_⟩
    intro x hx
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, (le_min_iff.mp hx.2).2]
  refine ⟨max a (y-ρ/2), y, max_lt (lt_of_le_of_ne hy.1 (Ne.symm e)) (by linarith),
    Icc_subset_Icc (le_max_left _ _) hy.2, ?_⟩
  intro x hx
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.2, (max_le_iff.mp hx.1).2]

theorem real_interval {a b : ℝ} {H : ℕ → ℕ → ℝ → ℝ} {c : ℕ → ℕ}
    (lt : a < b) (s : RealSamples (Icc a b) H) (hc : StrictMono c) :
    ∃ d e : ℝ, d < e ∧ Icc d e ⊆ Icc a b ∧ ∃ p r : ℕ → ℕ, StrictMono p ∧ StrictMono r ∧
      ∃ l > (0 : ℝ), ∀ i N, i ≤ N → ∀ x ∈ Icc d e, l ≤ H (p i) (c (r N)) x := by
  obtain ⟨l, hl, ρ, pos, h⟩ := s
  obtain ⟨K, sub, fin, cover⟩ := finite_cover_balls_of_compact
    (isCompact_Icc (a := a) (b := b)) (half_pos pos)
  let Q (i N : ℕ) (y : ℝ) := ∀ x ∈ Icc a b, dist x y < ρ/2 → l ≤ H i (c N) x
  have w (m : ℕ) : ∃ J : Finset ℕ, (∀ i ∈ J, m ≤ i) ∧
      ∀ᶠ N in atTop, ∃ i ∈ J, ∃ y ∈ K, Q i N y := by
    obtain ⟨J, later, good⟩ := h m
    refine ⟨J, later, ?_⟩
    filter_upwards [hc.tendsto_atTop.eventually good] with N ⟨i, hi, x, hx, f⟩
    obtain ⟨y, mem, hy⟩ := mem_iUnion₂.mp (cover hx)
    refine ⟨i, hi, y, mem, fun z hz close => f z hz ?_⟩
    have gt := Metric.mem_ball.mp hy
    linarith [dist_triangle z y x, dist_comm x y]
  obtain ⟨y, hy, p, r, hp, hr, k⟩ := common_colour fin w
  obtain ⟨d, e, de, inside, near⟩ := subinterval lt (sub hy) (half_pos pos)
  exact ⟨d, e, de, inside, p, r, hp, hr, l, hl, fun i N hN x hx =>
    k i N hN x (inside hx) (near x hx)⟩

#print axioms PhysicalSector.common_colour
#print axioms PhysicalSector.RealSamples
#print axioms PhysicalSector.subinterval
#print axioms PhysicalSector.real_interval
end PhysicalSector
