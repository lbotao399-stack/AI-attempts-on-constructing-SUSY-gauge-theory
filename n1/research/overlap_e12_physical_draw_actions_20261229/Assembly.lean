import TwoRows
import Localized

noncomputable section
namespace Overlap.PhysicalDraw
set_option maxHeartbeats 1000000

open Filter Topology Finset

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem gluino_bound (P e w nu A K U : V) (z b η : ℝ)
    (h : ‖A-K‖ ≤ η) (hu : ‖U‖ ≤ b) :
    ‖completed P e w nu (z • U) A K‖ ≤ η + |z| * b := by
  have t := transferred P e w nu (z • U) A K 0 η (|z| * b) h (by
    rw [sub_zero, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg z))
  rwa [sub_zero] at t

theorem gauge_error (q : ℝ) (R L T : V) :
    gauge q R L - (-T) = -q⁻¹ • ((R - T) + L) + (1-q⁻¹) • T := by
  unfold gauge
  simp only [smul_add, smul_sub, sub_smul, one_smul, neg_smul]
  abel

theorem gauge_bound (P e w nu A K R U T : V) (q z b η r : ℝ)
    (h : ‖A-K‖ ≤ η) (hu : ‖U‖ ≤ b) (hr : ‖R-T‖ ≤ r) :
    ‖completed P e w nu (gauge q R (z • U)) A K + T‖ ≤
      η + (|q⁻¹| * (r + |z| * b) + |1-q⁻¹| * ‖T‖) := by
  rw [← sub_neg_eq_add]
  apply transferred _ _ _ _ _ _ _ _ _ _ h
  rw [gauge_error]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_neg]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hr ?_)) (abs_nonneg _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs]

variable {ι D : Type*} [DecidableEq ι] {l : Filter D}

omit [NormedSpace ℝ V] in
theorem convergence (P e w nu A K B : D → V) (T : V)
    (h : Tendsto (fun i => A i - K i) l (𝓝 0)) (hb : Tendsto B l (𝓝 T)) :
    Tendsto (fun i => completed (P i) (e i) (w i) (nu i) (B i) (A i) (K i)) l (𝓝 T) := by
  have u := hb.sub h
  rw [sub_zero] at u
  refine u.congr (fun i => ?_)
  have t := remainder (P i) (e i) (w i) (nu i) (B i) (A i) (K i)
  change B i - (A i - K i) = _
  rw [eq_add_of_sub_eq t]
  abel

omit [NormedSpace ℝ V] in
/-- Only the disjoint blocks need convergence hypotheses. -/
theorem marked_convergence (S : Finset (Finset ι)) (L : Finset ι)
    (d : D → V) (c : D → Finset ι → V) (k j : Finset ι → V)
    (hd : Tendsto d l (𝓝 (∑ a ∈ S, k a)))
    (he : ∀ a ∈ S, Disjoint a L → Tendsto (fun i => c i a) l (𝓝 (k a)))
    (hj : ∀ a ∈ S, ¬ Disjoint a L → k a = j a) :
    Tendsto (fun i => extractMark S L (d i) (c i)) l
        (𝓝 (∑ a ∈ S with ¬ Disjoint a L, j a)) := by
  rw [← extract_local S L k j hj]
  apply hd.sub
  exact tendsto_finset_sum _ fun a ha => he _ (mem_filter.mp ha).1 (mem_filter.mp ha).2

theorem two_priorities (q z : D → ℝ) (R U : D → V) (T F : V)
    (hq : Tendsto q l (𝓝 1)) (hz : Tendsto z l (𝓝 0))
    (hr : Tendsto R l (𝓝 T)) (hu : Tendsto U l (𝓝 F)) :
    Tendsto (fun i => z i • U i) l (𝓝 0) ∧
    Tendsto (fun i => gauge (q i) (R i) (z i • U i)) l (𝓝 (-T)) := by
  have a := hz.smul hu
  rw [zero_smul] at a
  refine ⟨a, ?_⟩
  have b := (hq.inv₀ one_ne_zero).neg.smul (hr.add a)
  rwa [inv_one, add_zero, neg_smul, one_smul] at b

#print axioms Overlap.PhysicalDraw.gluino_bound
#print axioms Overlap.PhysicalDraw.gauge_error
#print axioms Overlap.PhysicalDraw.gauge_bound
#print axioms Overlap.PhysicalDraw.convergence
#print axioms Overlap.PhysicalDraw.marked_convergence
#print axioms Overlap.PhysicalDraw.two_priorities

end Overlap.PhysicalDraw
