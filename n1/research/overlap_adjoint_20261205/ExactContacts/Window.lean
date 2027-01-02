import ExactContacts.Contributions

/-!
# A smooth partition between the two lifts in each direction

The sum over the sixteen sheets of the P cover is exactly one.
Coordinates here follow `Auxiliary.pos`, including the cyclic shift.
-/

noncomputable section
open GoT LatticeGap.Xi
open scoped ContDiff ComplexOrder
namespace ExactContacts.Marked

def share (t : ℝ) : ℝ :=
  Real.smoothTransition (2*t+3/2) - Real.smoothTransition (2*t-1/2)

theorem share_pos (t : ℝ) : 0 ≤ share t := by
  unfold share
  by_cases b : 2*t-1/2 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos b,sub_zero]
    exact Real.smoothTransition.nonneg _
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t+3/2 by linarith)]
  exact sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem share_sum {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) :
    share (t-1) + share t = 1 := by
  unfold share
  rw [show 2*(t-1)+3/2 = 2*t-1/2 by ring,
    Real.smoothTransition.zero_of_nonpos (show 2*(t-1)-1/2 ≤ 0 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t+3/2 by linarith)]
  ring

theorem share_support {t : ℝ} (h : share t ≠ 0) : |t| < 3/4 := by
  rw [abs_lt]
  unfold share at h
  constructor
  · by_contra! a
    exact h (by rw [Real.smoothTransition.zero_of_nonpos (show 2*t+3/2 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show 2*t-1/2 ≤ 0 by linarith),sub_self])
  by_contra! a
  exact h (by rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t+3/2 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t-1/2 by linarith),sub_self])

theorem share_smooth : ContDiff ℝ ∞ share :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

def chart (d : ℝ) (x : E4) : Fin 4 → ℝ := fun i => x (i+1)/d

def sheet (d : ℝ) (x : E4) := ∏ i, share (chart d x i)

theorem chart_smooth (d : ℝ) : ContDiff ℝ ∞ (chart d) :=
  contDiff_pi.mpr fun i => (EuclideanSpace.proj (𝕜 := ℝ) (i+1)).contDiff.div_const d

theorem sheet_smooth (d : ℝ) : ContDiff ℝ ∞ (sheet d) :=
  contDiff_prod fun i _ => share_smooth.comp (contDiff_pi.mp (chart_smooth d) i)

def closed (r : ℝ) : Set E4 := {x | ∀ i, |x i| ≤ r}

theorem closed_compact (r : ℝ) : IsCompact (closed r) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).toHomeomorph
  have a : closed r = e ⁻¹' Set.Icc (fun _ => -r) (fun _ => r) := by
    ext x
    change (∀ i, |x i| ≤ r) ↔ (∀ i, -r ≤ x i) ∧ (∀ i, x i ≤ r)
    simp only [abs_le,forall_and]
  rw [a]
  exact e.isCompact_preimage.mpr isCompact_Icc

variable {d : ℝ}

theorem sheet_support (p : 0 < d) : tsupport (sheet d) ⊆ closed (3/4*d) := by
  refine closure_minimal (fun x a μ => ?_) (closed_compact _).isClosed
  have b : share (chart d x (μ-1)) ≠ 0 := fun e =>
    a (Finset.prod_eq_zero (Finset.mem_univ (μ-1)) e)
  have h := share_support b
  rw [chart,sub_add_cancel,abs_div,abs_of_pos p,div_lt_iff₀ p] at h
  exact h.le

theorem sheet_compact (p : 0 < d) : HasCompactSupport (sheet d) :=
  (closed_compact _).of_isClosed_subset (isClosed_tsupport _) (sheet_support p)

end ExactContacts.Marked
