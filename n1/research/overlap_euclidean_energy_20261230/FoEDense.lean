import FoEClaim
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Extend Euclidean analyticity from a total test set without a domain assumption
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex
namespace EuclideanEnergy
variable {T : Theory}

variable {B : ℝ → T.H →L[ℂ] T.H}

theorem compare (b : Continuation T B) (w v a d : T.H) {z : ℂ} (h : 0 < z.im) :
    dist (Kernel T B w v z) (Kernel T B a d z) ≤
      ‖w-a‖ * ‖v‖ + ‖a‖ * ‖v-d‖ := by
  let L := (B z.im).comp (T.U.trans (z.re • axis)).toContinuousLinearEquiv.toContinuousLinearMap
  have k (u : T.H) : ‖L u‖ ≤ ‖u‖ := by
    exact (b.contraction _ h _).trans (le_of_eq ((T.U.trans _).norm_map u))
  rw [dist_eq_norm]
  change ‖⟪w,L v⟫_ℂ - ⟪a,L d⟫_ℂ‖ ≤ _
  rw [show ⟪w,L v⟫_ℂ - ⟪a,L d⟫_ℂ = ⟪w-a,L v⟫_ℂ + ⟪a,L (v-d)⟫_ℂ by
    rw [inner_sub_left,map_sub,inner_sub_right];ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (k v) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (k _) (norm_nonneg _))))

theorem interior (b : Continuation T B) (w v : T.H) :
    DifferentiableOn ℂ (Kernel T B w v) {z | 0 < z.im} := by
  obtain ⟨W,d,g⟩ := b.dense
  obtain ⟨u,p,t⟩ := mem_closure_iff_seq_limit.mp (d w)
  obtain ⟨y,q,a⟩ := mem_closure_iff_seq_limit.mp (d v)
  have k : Tendsto (fun n => ‖w-u n‖ * ‖v‖ + ‖u n‖ * ‖v-y n‖) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := w)).sub t).norm.mul_const ‖v‖).add
      (t.norm.mul ((tendsto_const_nhds (x := v)).sub a).norm)
  have j : TendstoUniformlyOn (fun n => Kernel T B (u n) (y n)) (Kernel T B w v)
      atTop {z | 0 < z.im} := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε e
    filter_upwards [k.eventually (gt_mem_nhds e)] with n h z hz
    exact lt_of_le_of_lt (compare b w v _ _ hz) h
  exact j.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => g _ (p n) _ (q n))
    (isOpen_lt continuous_const Complex.continuous_im)

#print axioms EuclideanEnergy.compare
#print axioms EuclideanEnergy.interior
end EuclideanEnergy
