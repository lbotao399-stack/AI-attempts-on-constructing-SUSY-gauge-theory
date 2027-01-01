import ChargeLimit.GDTheorem
import ChargeLimit.GLTheorem
import ChargeLimit.IREven

/-! A compact annulus wide enough to put a mesh point and its entire cell on a single common radius. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}

def strip := {p : Base | p.1 ∈ Icc 0 (4*Real.pi) ∧ p.2.1 ∈ Icc 0 1 ∧
  ‖p.2.2‖ ∈ Icc (1/2) 2 ∧ ∀ a, |p.1 * p.2.2 a| ≤ Real.pi}

lemma strip_closed : IsClosed strip := by
  have hc : IsClosed {p : Base | ∀ a, |p.1 * p.2.2 a| ≤ Real.pi} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  simp only [strip,Set.setOf_and]
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_Icc.preimage (by fun_prop)).inter
      ((isClosed_Icc.preimage (by fun_prop)).inter hc))

lemma strip_compact : IsCompact strip := by
  apply (isCompact_Icc (a:=(0:ℝ)) (b:=4*Real.pi) |>.prod
    ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_closedBall (0:Space) 2))).of_isClosed_subset
     strip_closed
  exact fun p hp => ⟨hp.1,hp.2.1,by simpa using hp.2.2.1.2⟩

lemma strip_safe (hp : p ∈ strip) : Safe p.1 p.2.1 p.2.2 := by
  right
  exact ⟨norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num) hp.2.2.1.1)),fun a =>
    (hp.2.2.2 a).trans_lt (by linarith [Real.pi_pos])⟩

lemma strip_bound (i j : Fin 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ strip, |profile i j p| ≤ C := by
  have hc : ContinuousOn (profile i j) strip := fun p hp =>
    ((VectorLoop.regular i j _ _ _ (strip_safe hp)).continuousAt).continuousWithinAt
  obtain ⟨C,h⟩ := strip_compact.exists_bound_of_continuousOn hc
  exact ⟨max C 0,le_max_right _ _,fun p hp =>
    by rw [← Real.norm_eq_abs]; exact (h p hp).trans (le_max_left _ _)⟩

end ChargeLimit.VectorLoop.MeshLimit
