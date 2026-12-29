import XuGap.Sprint03Marked
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Choose.Sum

/-! One-sided sampling on the increasing side of the log density.
The vanishing at the near end of the Taylor remainder is essential when
the original score is large. -/
noncomputable section
open MeasureTheory Finset
namespace XuGap.Sprint03

def node {k : ℕ} (i : Fin k) : ℝ := (i.val : ℝ) + 1

theorem node_inj (k : ℕ) : Function.Injective (node (k := k)) := by
  intro i j h
  apply Fin.ext
  unfold node at h
  exact_mod_cast add_right_cancel h

/-- Evaluation of the j-th derivative at zero on all polynomials of degree < k. -/
theorem stencil {k : ℕ} (j : Fin k) :
    ∃ a : Fin k → ℝ, ∀ p : ℕ, p < k →
      (∑ i, a i * node i ^ p) = if p = j.val then (Nat.factorial j.val : ℝ) else 0 := by
  have h : IsUnit (Matrix.vandermonde (node (k := k))) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact node_inj k
  obtain ⟨a, ha⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr h
    (fun p => if p.val = j.val then (Nat.factorial j.val : ℝ) else 0)
  refine ⟨a, fun p hp => ?_⟩
  exact congrFun ha ⟨p, hp⟩

theorem kernel_near_zero {k : ℕ} {j : Fin k} {a : Fin k → ℝ}
    (ha : ∀ p : ℕ, p < k →
      (∑ i, a i * node i ^ p) = if p = j.val then (Nat.factorial j.val : ℝ) else 0)
    (t : ℝ) :
    (∑ i, a i * (node i - t) ^ (k-1)) =
    (Nat.factorial j.val : ℝ) * (-t) ^ (k-1-j.val) * ((k-1).choose j.val : ℝ) := by
  have hk : k-1+1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero (by
    intro h
    have := j.isLt
    omega))
  simp_rw [sub_eq_add_neg (node _), add_pow, hk, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (p : ℕ) (hp : p ∈ range k) :
      (∑ i, a i * (node i ^ p * (-t) ^ (k-1-p) * ((k-1).choose p : ℝ))) =
      (if p = j.val then (Nat.factorial j.val : ℝ) else 0) * (-t) ^ (k-1-p) *
        ((k-1).choose p : ℝ) := by
    rw [← ha p (mem_range.mp hp), sum_mul, sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [sum_congr rfl hterm, sum_eq_single_of_mem j.val (mem_range.mpr j.isLt)]
  · simp
  · intro p _ hp
    simp [hp]

/-- A sign chosen at the evaluation point is handled by domination by both
fixed translations. No invariance of the selected map is required. -/
theorem both_signs {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (X : Motion μ)
    {F f : Ω → ℝ} (hf : Integrable f μ) (hc : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (s : ℝ) (choice : ∀ x, f x ≤ F (X.act s x) ∨ f x ≤ F (X.act (-s) x)) :
    (∫ x, f x ∂μ) ≤ 2 * ∫ x, F x ∂μ := by
  have he (t : ℝ) : (∫ x, F (X.act t x) ∂μ) = ∫ x, F x ∂μ := by
    rw [← integral_map (X.pres t).measurable.aemeasurable hc.aestronglyMeasurable,
      (X.pres t).map_eq]
  have hi (t : ℝ) : Integrable (fun x => F (X.act t x)) μ :=
    compact_L1 μ (hc.comp (X.cont t))
  have h : (∫ x, f x ∂μ) ≤ ∫ x, F (X.act s x) + F (X.act (-s) x) ∂μ := by
    apply integral_mono hf ((hi s).add (hi (-s)))
    intro x
    rcases choice x with hx|hx
    · exact hx.trans (le_add_of_nonneg_right (hn _))
    exact hx.trans (le_add_of_nonneg_left (hn _))
  rw [integral_add (hi s) (hi (-s)), he, he, ← two_mul] at h
  exact h

end XuGap.Sprint03
#print axioms XuGap.Sprint03.node
#print axioms XuGap.Sprint03.node_inj
#print axioms XuGap.Sprint03.stencil
#print axioms XuGap.Sprint03.kernel_near_zero
#print axioms XuGap.Sprint03.both_signs
